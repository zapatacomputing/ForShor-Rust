use super::*;

// Small H1 examples: controlled-tree and size-shave.
fn tree() -> Value {
    json!({"mode":"PhaseProduct", "exact_widths":true, "scratch_negation":false,
        "overflow":"grow", "tree":[2,0,3,0,1,1], "bands":[{"threshold":700,"k":2,
            "points":[[false,0],[true,0],[false,1]],
            "ops":[[4,0],[4,1],[3,1,0,0,0],[4,1],[3,1,0,1,0]]}]})
}

fn bands(overflow: &str) -> Value {
    json!({"mode":"PhaseProduct", "exact_widths":true, "scratch_negation":false,
        "overflow":overflow, "bands":[{"threshold":14,"k":2,
            "points":[[false,0],[false,-1],[false,1]],
            "ops":[[4,0],[2,1],[3,0,1,0,0],[4,0],[2,1],[3,0,1,0,0],
                   [3,0,1,0,0],[4,0],[3,0,1,1,0]]}]})
}

fn uniform(kernel: &Value, measured: bool) -> Value {
    let mut roles = json!({});
    for role in [
        "step1", "step5", "step2", "step4", "data", "work", "scratch",
    ] {
        roles[role] = kernel.clone();
    }
    if !measured {
        roles["exponent"] = kernel.clone();
    }
    roles
}

fn partition(report: &Value) -> bool {
    let windows = &report["disjoint_half_open"];
    let mut next = 0;
    for key in [
        "data",
        "work",
        "scratch",
        "flag",
        "exponent",
        "data_reserve",
        "work_reserve",
        "scratch_reserve",
        "exponent_reserve",
        "serial_temporaries",
    ] {
        let range = &windows[key];
        if range[0] != next || range[1].as_u64().unwrap() < next {
            return false;
        }
        let end = range[1].as_u64().unwrap();
        if let Some(owner) = key.strip_suffix("_reserve") {
            if report["reserve_need"][owner] != end - next {
                return false;
            }
        }
        if key == "serial_temporaries" && end == next {
            return false;
        }
        next = end;
    }
    report["Q_disjoint"] == next
}

fn check(part: &Value, role: &str, count: u64, base: u64, rotations: u64) {
    assert_eq!(part["role"], role);
    assert_eq!(part["count"], count);
    assert_eq!(part["base_T"], base.to_string(), "{role}");
    assert_eq!(part["rotations"], rotations.to_string(), "{role}");
}

#[test]
fn selected_reserves_precede_balancing_and_never_borrow_exponent() {
    let mut roles = uniform(&json!("leaf"), false);
    let mut product = tree();
    product["tree"] = json!([0]);
    roles["step4"] = product;
    roles["exponent"] = tree();
    roles["scratch"] = tree();
    let original = assemble(&roles, 4, 5, 7, Tail::Split).unwrap();
    assert_eq!(original["parts"][3]["reference"]["placement"], "balanced");
    assert_eq!(original["reserve_need"]["scratch"], 8);
    let choices = json!({"scratch":{"choice":"directCT","t":2}});
    let selected = assemble_selected(&roles, 4, 5, 7, Tail::Split, &choices).unwrap();
    assert_eq!(selected["reserve_need"], json!({"data":2,"work":2,"scratch":1,"exponent":9}));
    let step = &selected["parts"][3];
    assert_eq!(step["reference"]["available"], json!([1,0]));
    assert_eq!(step["reference"]["placement"], "rectangle");
    let (base, rotations) = leaf(6, 13, false);
    check(step, "step4", 14, 14 * base, 14 * rotations);
    let reference = &selected["parts"][7]["reference"];
    assert_eq!(reference["workspace"], 0);
    assert_eq!(reference["serial_workspace"], 1);
    assert_eq!(reference["request_sha256"], original["parts"][7]["reference"]["request_sha256"]);
    assert!(reference.get("source").is_none());
    assert!(partition(&selected));
    assert_eq!(assemble(&roles, 4, 5, 7, Tail::Split).unwrap(), original);
}

#[test]
fn selected_shared_gradient_has_one_owner_and_one_charge() {
    let roles = uniform(&json!("leaf"), false);
    let band = json!({"backend":"catalytic","target":"exact"});
    let choices = json!({"data":band,"work":band,"scratch":band,"exponent":band});
    let row = assemble_selected(&roles, 3, 5, 6, Tail::Split, &choices).unwrap();
    let parts = row["parts"].as_array().unwrap();
    assert_eq!(parts.len(), 10);
    check(&parts[9], "fourier_prep", 1, 1, 8);
    for (i, role, width, calls) in [(4,"data",4,12), (5,"work",5,12),
        (6,"exponent",6,1), (7,"scratch",11,24)] {
        check(&parts[i], role, calls, 4 * width * (width - 1) * calls, 0);
        let r = &parts[i]["reference"];
        assert_eq!(r["xw"], width);
        assert_eq!(r["zw"], 0);
        assert_eq!(r["controlled"], false);
        assert_eq!(r["workspace"], 0);
        assert_eq!(r["serial_workspace"], 2 * (width - 1));
    }
    assert_eq!(row["fourier_effects"]["required_synthesis"], json!({"fourier_prep":"ross_selinger"}));
    assert_eq!(row["reserve_need"], json!({"data":1,"work":1,"scratch":1,"exponent":0}));
    assert_eq!(row["registers"], 27);
    // v1.1.0: terminal products hold their leaf circuit's ancillas.
    assert_eq!(row["disjoint_half_open"]["serial_temporaries"], json!([30,71]));
    assert_eq!(row["disjoint_half_open"]["fourier"], json!([71,82]));
    assert_eq!(row["Q_live"], 82);
    assert_eq!(row["Q_disjoint"], 82);
}

#[test]
fn selected_domain_and_failures() {
    let mut roles = uniform(&json!("leaf"), false);
    let direct = json!({"choice":"directCT","t":1});
    let selection = json!({"data":direct});
    for bad in [json!(null), json!({"step1":direct}), json!({"work":{"choice":"classic","m":0}}),
        json!({"data":{"target":"approximate","backend":"ross_selinger","max_error":"10e-6"}}),
        json!({"exponent":{"target":"exact","backend":"catalytic"}})] {
        assert!(assemble_selected(&roles, 4, 5, 3, Tail::Split, &bad).is_err());
    }
    let max = native_param::MAX_WIDTH;
    assert!(assemble_selected(&roles, max, max + 1, 2, Tail::Split, &selection).is_err());
    for invalid in [json!({"terminal":true,"leaf_method":"signed"}), json!({"overflow":"grow"})] {
        roles["data"] = invalid;
        assert!(assemble_selected(&roles, 4, 5, 3, Tail::Split, &selection).is_err());
    }
    let roles = uniform(&json!("leaf"), true);
    for tail in [Tail::External, Tail::Feedback] {
        let bad = json!({"exponent":direct});
        assert!(assemble_selected(&roles, 4, 5, 3, tail, &bad).is_err());
        assert!(assemble_selected(&roles, 4, 5, u64::MAX / 2, tail, &json!({"scratch":direct})).is_err());
        let native = assemble(&roles, 4, 5, 3, tail).unwrap();
        let choices = json!({"work":{"choice":"exact"},"data":{"target":"exact","backend":"ross_selinger"}});
        let mut selected = assemble_selected(&roles, 4, 5, 3, tail, &choices).unwrap();
        let effects = selected.as_object_mut().unwrap().remove("fourier_effects").unwrap();
        assert_eq!(effects["required_synthesis"], json!({"data":"ross_selinger"}));
        assert_eq!(native, selected);
    }
}

#[test]
fn homogeneous_matches_linked_h1() {
    for req in [tree(), bands("grow"), bands("shave")] {
        for (n, w, m) in [
            (2, 3, 1),
            (4, 5, 7),
            (4, 500, 3),
            (13, 19, 22),
            (2048, 2347, 4095),
        ] {
            let h1 = if req["overflow"] == "shave" {
                native_j5param::derive(&req, n, w, m)
            } else {
                native_param::derive(&req, n, w, m)
            }
            .unwrap();
            for measured in [false, true] {
                let row = derive(&uniform(&req, measured), n, w, m, measured).unwrap();
                let readout = if measured { "measured" } else { "coherent" };
                let active = n + w + (n + w + 3) + 2 + if measured { 1 } else { m };
                assert_eq!(row["registers"], active);
                for (metric, extra) in [("Q_live", "extra"), ("Q_disjoint", "disjoint_extra")] {
                    assert_eq!(
                        row[metric],
                        active + h1[format!("{readout}_{extra}")].as_u64().unwrap()
                    );
                }
                assert!(partition(&row));
                for (i, key) in [
                    "step1", "step5", "step2", "step4", "data", "work", "exponent", "scratch",
                    "own",
                ]
                .iter()
                .enumerate()
                {
                    let part = &row["parts"][i];
                    if measured && i == 6 {
                        check(part, "feedback", m - 1, 0, m - 1);
                        continue;
                    }
                    let old = &h1["parts"][i];
                    let count = if i == 8 {
                        m
                    } else {
                        old["count"].as_u64().unwrap()
                    };
                    check(
                        part,
                        key,
                        count,
                        old["base"].as_u64().unwrap(),
                        old["rotations"].as_u64().unwrap(),
                    );
                    if i < 4 && req["overflow"] == "grow" {
                        for field in ["placement", "nominal_extra", "selected_extra"] {
                            assert_eq!(part["reference"][field], old[field]);
                        }
                    }
                }
            }
        }
    }
}

fn leaf(x: u64, z: u64, control: bool) -> (u64, u64) {
    let multiply = 2 * x * z - x.max(z);
    let signs = (2 * x - 1) + (2 * z - 1);
    (
        8 * (multiply + signs) + 4 * u64::from(control) * (x + z),
        x + z,
    )
}

fn qft(bits: u64, internal: bool) -> (u64, u64) {
    if bits == 1 {
        return (0, 0);
    }
    let (l, r) = (bits / 2, bits - bits / 2);
    let (a, b) = qft(l, internal);
    let (c, d) = qft(r, internal);
    let (t, rot) = if internal {
        // Below the first threshold: signed twiddle, no compensation.
        (0, 3 * (l + 1) * (r + 1))
    } else {
        leaf(l + 1, r + 1, false)
    };
    (a + c + t, b + d + rot)
}

#[test]
fn terminal_matches_explicit_recursion_and_parity() {
    for (n, w, m) in [(2, 3, 1), (4, 6, 7), (8, 17, 60)] {
        let s = n + w + 3;
        for measured in [false, true] {
            let row = derive(&uniform(&json!("leaf"), measured), n, w, m, measured).unwrap();
            // Each terminal product holds the two split bits plus its own leaf
            // circuit's ancillas (`tariffs::leaf_need`); live is the worst phase.
            let need = |x: u64, z: u64| 2 + x + z + 2 * x.max(z);
            let p = &row["parts"];
            assert_eq!(p[0]["phase_extra"], need(n + 1, w + 1));
            assert_eq!(p[1]["phase_extra"], need(n + 2, w + 1));
            assert_eq!(p[2]["phase_extra"], need(w + 1, n + 2));
            assert_eq!(p[3]["phase_extra"], need(w + 1, s + 1));
            let worst = p.as_array().unwrap().iter().map(|q| q["phase_extra"].as_u64().unwrap()).max().unwrap();
            assert_eq!(row["live_extra"], worst);
            assert_eq!(row["disjoint_extra"], worst);
            assert!(partition(&row));
            let p = &row["parts"];
            for (i, role, count, (t, r)) in [
                (0, "step1", m, leaf(n + 1, w + 1, true)),
                (1, "step5", m, leaf(n + 2, w + 1, true)),
                (2, "step2", m, leaf(w + 1, n + 2, false)),
                (3, "step4", 2 * m, leaf(w + 1, s + 1, false)),
                (4, "data", 2 * m, qft(n + 1, false)),
                (5, "work", 2 * m, qft(w, false)),
                (7, "scratch", 4 * m, qft(s, false)),
                (
                    8,
                    "own",
                    m,
                    (4 * (fold::template_adders(n, s, forshor_schema::AdderChoice::Cuccaro).0 + 6 * fold::negate(s)), 0),
                ),
            ] {
                check(&p[i], role, count, t * count, r * count);
            }
            if measured {
                check(&p[6], "feedback", m - 1, 0, m - 1);
            } else {
                let (t, r) = qft(m, false);
                check(&p[6], "exponent", 1, t, r);
            }
        }
    }
}

#[test]
fn mixed_guards_only_use_their_owners_and_count_unsigned_corrections() {
    let mut root_leaf = tree();
    root_leaf["tree"] = json!([0]);
    let mut roles = json!({"step1":bands("shave"), "step5":"leaf", "step2":bands("shave"),
        "step4":root_leaf, "data":bands("shave"), "work":"leaf", "exponent":tree(), "scratch":tree()});
    let row = derive(&roles, 4, 5, 7, false).unwrap();
    let parts = &row["parts"];
    // Unsigned 4x5 = 4x4 and four 1x1s, plus 2*(4-1) corrective taps.
    check(&parts[0], "step1", 7, 7 * 8 * 26, 7 * 5 * 26);
    assert_eq!(parts[0]["reference"]["counters"]["LIN"], 29);
    let (t, r) = leaf(6, 6, true);
    check(&parts[1], "step5", 7, 7 * t, 7 * r);
    check(&parts[2], "step2", 7, 0, 7 * 3 * (25 + 8));
    let (t, r) = leaf(6, 6, false);
    check(&parts[3], "step4", 14, 14 * 3 * t, 14 * 3 * r);
    let (_, r) = qft(5, true);
    check(&parts[4], "data", 14, 0, 14 * r);
    assert_eq!(parts[3]["reference"]["available"], json!([1, 7]));
    assert_eq!(
        row["reserve_need"],
        json!({"data":2,"work":2,"scratch":8,"exponent":9})
    );
    assert_eq!(row["disjoint_extra"], 29);
    assert!(partition(&row));

    // Keep the exponent spare but remove scratch spare: the three-bit
    // wide pad no longer fits. Borrowing the exponent would undercharge.
    roles["scratch"] = json!("leaf");
    let mut changed = derive(&roles, 4, 5, 7, false).unwrap();
    let (t, r) = leaf(6, 13, false);
    check(&changed["parts"][3], "step4", 14, 14 * t, 14 * r);
    assert_eq!(changed["parts"][3]["reference"]["placement"], "rectangle");
    // split + the 6x13 product leaf, 6+13+2*13 = 45.
    assert_eq!(changed["disjoint_extra"], 2 + 45);
    assert!(partition(&changed));
    changed["disjoint_half_open"]["scratch_reserve"] =
        changed["disjoint_half_open"]["data_reserve"].clone();
    assert!(!partition(&changed));
}

#[test]
fn eight_distinct_programs_do_not_alias_on_equal_widths() {
    let mut roles = json!({
        "step1":tree(), "step5":bands("shave"), "step2":"leaf", "step4":bands("grow"),
        "data":bands("grow"), "work":bands("shave"), "exponent":tree(), "scratch":bands("grow")
    });
    roles["step1"]["tree"] = json!([0]);
    roles["data"]["bands"][0]["threshold"] = json!(20);
    roles["work"]["bands"][0]["threshold"] = json!(16);
    roles["scratch"]["bands"][0]["threshold"] = json!(50);
    let row = derive(&roles, 17, 18, 18, false).unwrap();
    let parts = &row["parts"];
    assert!(partition(&row));

    // The three transforms have width 18, but terminal twiddles, signed
    // AF grids and an explicit tree have three different cost recurrences.
    let (base, rotations) = qft(18, false);
    check(&parts[4], "data", 36, 36 * base, 36 * rotations);
    let (base, rotations) = qft(18, true);
    check(&parts[5], "work", 36, 36 * base, 36 * rotations);
    let old = native_param::derive(&roles["exponent"], 17, 18, 18).unwrap();
    let iqft = &old["parts"][6];
    check(
        &parts[6],
        "exponent",
        1,
        iqft["base"].as_u64().unwrap(),
        iqft["rotations"].as_u64().unwrap(),
    );

    // Step 5 and Step 2 both have shape 19x19. Compare their swapped
    // bindings against signed single-product calls plus unsigned corrections.
    let mut swapped = roles.clone();
    swapped["step2"] = roles["step5"].clone();
    swapped["step5"] = roles["step2"].clone();
    swapped["work"] = roles["data"].clone();
    swapped["data"] = roles["work"].clone();
    let other = derive(&swapped, 17, 18, 18, false).unwrap();
    let changed = &other["parts"];
    assert_eq!(parts[4]["per_call"], changed[5]["per_call"]);
    assert_eq!(parts[5]["per_call"], changed[4]["per_call"]);
    for (p, control) in [(parts, true), (changed, false)] {
        let signed = native_j5param::product(&roles["step5"], 18, 18, control).unwrap();
        let t = signed["base_T"].as_u64().unwrap() + if control { 34 * 8 } else { 0 };
        let r = signed["rotations"].as_u64().unwrap() + 34 * if control { 5 } else { 3 };
        let (a, b) = leaf(19, 19, !control);
        if control {
            check(&p[1], "step5", 18, 18 * t, 18 * r);
            check(&p[2], "step2", 18, 18 * a, 18 * b);
        } else {
            check(&p[2], "step2", 18, 18 * t, 18 * r);
            check(&p[1], "step5", 18, 18 * a, 18 * b);
        }
    }
}

#[test]
fn reject_aliases_unrestored_programs_and_bad_sizes() {
    let leaf = uniform(&json!("leaf"), true);
    for (n, w, m) in [(1, 3, 1), (2, 2, 1), (2, 3, 0), (3, u64::MAX, 1)] {
        assert!(derive(&leaf, n, w, m, true).is_err());
    }
    let mut renamed = leaf.clone();
    renamed.as_object_mut().unwrap().remove("step2");
    renamed["exponent"] = json!("leaf");
    assert!(derive(&renamed, 2, 3, 1, true).is_err());
    assert!(derive(&leaf, 2, 3, 1, false).is_err());
    for (field, value) in [
        ("exact_widths", json!(false)),
        ("mode", json!("PhaseTripleProduct")),
        ("scratch_negation", json!(1)),
        ("sliced_add", json!("true")),
        ("overflow", json!("other")),
    ] {
        let mut bad = leaf.clone();
        bad["work"] = tree();
        bad["work"][field] = value;
        assert!(derive(&bad, 2, 3, 1, true).is_err());
    }
    for mode in ["grow", "shave"] {
        let mut bad = leaf.clone();
        bad["step5"] = bands(mode);
        assert!(derive(&bad, 2, 1 << 20, 1, true).is_err());
        bad["step5"]["bands"][0]["ops"]
            .as_array_mut()
            .unwrap()
            .pop();
        assert!(derive(&bad, 2, 3, 1, true).is_err());
    }
    let huge = derive(&leaf, 2, 3, u64::MAX, true).unwrap();
    assert_eq!(
        huge["parts"][7]["count"].to_string(),
        (4 * u128::from(u64::MAX)).to_string()
    );
    assert!(derive(&uniform(&json!("leaf"), false), 2, 3, u64::MAX, false).is_err());
}

fn signed(mut request: Value) -> Value {
    request["leaf_method"] = json!("signed");
    request
}

fn shifted() -> Value {
    let mut program = bands("grow");
    let ops = program["bands"][0]["ops"].as_array_mut().unwrap();
    ops.extend([json!([3, 0, 1, 0, 2]), json!([3, 0, 1, 1, 2])]);
    program["sliced_add"] = json!(true);
    program
}

#[test]
fn plan_checks_and_assembly_share_structural_gate() {
    let terminal = signed(json!({"terminal":true}));
    let mut scratch = bands("grow");
    scratch["scratch_negation"] = json!(true);
    for req in [
        json!("leaf"),
        terminal.clone(),
        bands("shave"),
        tree(),
        signed(tree()),
        shifted(),
        signed(shifted()),
        scratch.clone(),
        signed(scratch.clone()),
    ] {
        validate_kernel(&req).unwrap();
        let mut roles = uniform(&json!("leaf"), true);
        roles["step1"] = req;
        derive(&roles, 17, 18, 2, true).unwrap();
    }
    let mut bad = vec![
        json!({"terminal":true}),
        signed(json!({"terminal":false})),
        signed(bands("shave")),
        json!({"leaf_method":"signed"}),
    ];
    for (mut req, key, value) in [
        (terminal, "sliced_add", json!(false)),
        (tree(), "terminal", json!(true)),
        (tree(), "leaf_method", json!(null)),
        (tree(), "leaf_method", json!("default")),
        (scratch, "sliced_add", json!(true)),
        (bands("shave"), "sliced_add", json!(true)),
        (bands("shave"), "scratch_negation", json!(true)),
        (signed(tree()), "tree", json!([0, 0])),
        (signed(tree()), "scratch_negation", json!(null)),
        (signed(tree()), "unexpected", json!(0)),
    ] {
        req[key] = value;
        bad.push(req);
    }
    let mut unrestored = signed(shifted());
    unrestored["bands"][0]["ops"].as_array_mut().unwrap().pop();
    bad.push(unrestored);
    for req in bad {
        assert!(validate_kernel(&req).is_err(), "{req}");
        let mut roles = uniform(&json!("leaf"), true);
        roles["work"] = req;
        assert!(derive(&roles, 4, 5, 1, true).is_err());
    }
}

#[test]
fn active_witness_uses_selected_geometry_and_raw_extended_hash() {
    let mut roles = uniform(&json!("leaf"), false);
    let mut root_leaf = signed(shifted());
    root_leaf["tree"] = json!([0]);
    roles["step4"] = root_leaf.clone();
    roles["scratch"] = tree();
    roles["exponent"] = signed(json!({"terminal":true}));
    let row = derive(&roles, 4, 5, 1, false).unwrap();
    let r = &row["parts"][3]["reference"];
    assert_eq!(r["active"], json!({"signed":true,"sliced_add":false}));
    assert_eq!(
        r["signed_saving_T_per_call"],
        (3 * (24 * 6 - 16)).to_string()
    );
    assert_eq!(r["signed_saving_T"], (6 * (24 * 6 - 16)).to_string());
    // A signed tree's peak is the signed recurrence itself (every leaf is
    // the signed shell, `tariffs::leaf_need(.., signed)`), so no flat excess.
    assert_eq!(r["signed_workspace"], 0);
    assert_eq!(r["expansion"][0]["base_T"], 16 * 6 * 6);
    assert_eq!(
        r["request_sha256"],
        format!(
            "{:x}",
            Sha256::digest(serde_json::to_vec(&root_leaf).unwrap())
        )
    );
    assert_eq!(
        row["parts"][6]["reference"]["active"],
        json!({"signed":false})
    );
    assert_eq!(row["parts"][6]["reference"]["signed_saving_T"], "0");
    assert!(partition(&row));
    // Changing scratch capacity declines the proposed square. Its three
    // copies must disappear from both the charge and the active witness.
    roles["scratch"] = json!("leaf");
    let other = derive(&roles, 4, 5, 1, false).unwrap();
    let p = &other["parts"][3];
    assert_eq!(p["reference"]["placement"], "rectangle");
    check(p, "step4", 2, 2 * 16 * 6 * 13, 2 * 19);
    assert_eq!(
        p["reference"]["signed_saving_T"],
        (2 * (16 * 19 - 8 * 13 - 16)).to_string()
    );
    // split + the 6x13 signed shell, min(6+39, 13+18)+1 = 32.
    assert_eq!(other["disjoint_extra"], 2 + 32);
    assert!(partition(&other));
}

#[test]
fn scratch_temporary_is_not_an_operand_or_a_template_negation() {
    let mut roles = uniform(&json!("leaf"), true);
    roles["step5"] = bands("grow");
    roles["step2"] = signed(shifted());
    let before = derive(&roles, 14, 15, 3, true).unwrap();
    roles["step5"]["scratch_negation"] = json!(true);
    let after = derive(&roles, 14, 15, 3, true).unwrap();
    assert!(partition(&after));
    assert_eq!(before["reserve_need"], after["reserve_need"]);
    for i in [0, 2, 3, 4, 5, 6, 7, 8] {
        assert_eq!(before["parts"][i], after["parts"][i]);
    }
    // 16x16: low+high ranges up to 382, hence w=10. Four negations
    // and eight adds; each of the three children is a terminal.
    let p = &after["parts"][1];
    let (t, r) = leaf(10, 10, true);
    // Cuccaro adders (the default): 2w-3 = 17 Toffoli each, like scratch negation.
    check(p, "step5", 3, 3 * (3 * t + 4 * (4 * 17 + 8 * 17)), 3 * 3 * r);
    assert_eq!(p["reference"]["active"], json!({"scratch_negation":true}));
    assert_eq!(
        p["reference"]["scratch_negation"]["operations_per_call"],
        "4"
    );
    // split + growth + max(scratch negation w+1 = 11, 10x10 leaf 10+10+2*10 = 40).
    assert_eq!(p["phase_extra"], 2 + 8 + 40);
    let sliced = &after["parts"][2]["reference"];
    assert_eq!(sliced["active"], json!({"signed":true,"sliced_add":true}));
    // Cuccaro: each of the two shift-2 adds on each side saves 2*2 Toffoli.
    assert_eq!(sliced["sliced_add"]["saved_T_per_call"], "64");
    let window = &after["disjoint_half_open"]["serial_temporaries"];
    assert_eq!(
        window[1].as_u64().unwrap() - window[0].as_u64().unwrap(),
        101
    );
    let small = derive(&roles, 4, 5, 3, true).unwrap();
    assert_eq!(
        small["parts"][1]["reference"]["active"],
        json!({"scratch_negation":false})
    );
    assert_eq!(
        small["parts"][2]["reference"]["active"],
        json!({"signed":true,"sliced_add":false})
    );
}

#[test]
fn signed_terminal_preserves_the_unrestricted_layout_path() {
    let terminal = signed(json!({"terminal":true}));
    let roles = uniform(&terminal, true);
    let n = 1u64 << 36;
    let row = derive(&roles, n, n + 2, u64::MAX, true).unwrap();
    assert!(partition(&row));
    let base = (Nat::from(n + 1) * (n + 3) * 16u32 + (2 * n + 4) * 4) * u64::MAX;
    assert_eq!(row["parts"][0]["base_T"], base.to_string());
    assert_eq!(row["parts"][6]["role"], "feedback");
    let external = assemble(&roles, 4, 6, 7, Tail::External).unwrap();
    assert_eq!(external["parts"].as_array().unwrap().len(), 8);
    assert_eq!(external["reserve_need"]["exponent"], 0);
    assert!(partition(&external));
}

#[test]
fn only_reached_shifted_rows_are_active() {
    let mut req = signed(shifted());
    req["bands"][0]["threshold"] = json!(40);
    req["bands"]
        .as_array_mut()
        .unwrap()
        .push(bands("grow")["bands"][0].clone());
    // Both requests recurse. Only the larger one visits the shifted band.
    let mut roles = uniform(&json!("leaf"), true);
    roles["step2"] = req;
    for (n, active, indices) in [(14, false, json!([])), (38, true, json!([0]))] {
        let row = derive(&roles, n, n + 1, 3, true).unwrap();
        let r = &row["parts"][2]["reference"];
        assert_eq!(r["active"], json!({"sliced_add":active, "signed":true}));
        assert_eq!(r["sliced_add"]["active_bands"], indices);
        assert_eq!(
            r["sliced_add"]["saved_T_per_call"],
            // Cuccaro (default): 2 * shift Toffoli saved per shifted add.
            if active { "64" } else { "0" }
        );
        assert!(r["plain_reserve"][0].as_u64().unwrap() > 0);
    }
}
