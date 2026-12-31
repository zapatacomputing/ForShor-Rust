//! Width tests for the standalone `qft` board, driven through the built `forshor` binary.
//!
//! The binary is `$FORSHOR_BIN` when set, otherwise the one Cargo builds for this package.

use num_bigint::BigUint;
use std::io::Write;
use std::process::{Command, Stdio};

fn binary() -> String {
    std::env::var("FORSHOR_BIN").unwrap_or_else(|_| {
        option_env!("CARGO_BIN_EXE_forshor")
            .expect("set FORSHOR_BIN to a built forshor binary")
            .to_string()
    })
}

/// Send one request line on stdin, return the last stdout line (one JSON object).
fn run(request: &str) -> String {
    let mut child = Command::new(binary())
        .arg("--clean")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("spawn forshor");
    child
        .stdin
        .take()
        .unwrap()
        .write_all(format!("{request}\n").as_bytes())
        .unwrap();
    let out = child.wait_with_output().unwrap();
    String::from_utf8(out.stdout)
        .unwrap()
        .lines()
        .last()
        .unwrap_or("")
        .to_string()
}

/// The string value of `"key":"..."` in a flat reply line.
fn field(reply: &str, key: &str) -> String {
    let pat = format!("\"{key}\":\"");
    let start = reply.find(&pat).unwrap_or_else(|| panic!("no {key} in {reply}")) + pat.len();
    let end = reply[start..].find('"').unwrap() + start;
    reply[start..end].to_string()
}

fn tail(width: u64, driver: &str) -> String {
    let req = match driver {
        "classic" => format!(r#"{{"board":"qft","width":{width},"driver":"classic","m":64}}"#),
        "catalytic" => format!(r#"{{"board":"qft","width":{width},"driver":"catalytic","m":64}}"#),
        _ => format!(r#"{{"board":"qft","width":{width},"driver":"directCT","t":64}}"#),
    };
    let reply = run(&req);
    assert!(reply.contains(r#""ok":true"#), "refused: {reply}");
    field(&reply, "tail_error_bound")
}

fn gcd(mut a: BigUint, mut b: BigUint) -> BigUint {
    while b != BigUint::from(0u32) {
        let r = &a % &b;
        a = b;
        b = r;
    }
    a
}

/// 44 * calls * ((dropped - 1) * 2^dropped + 1) / (7 * 2^w), reduced, as "num/den".
fn expected_band_tail(calls: u32, dropped: u64, w: u64) -> String {
    let num = ((BigUint::from(dropped - 1) << dropped) + 1u32) * 44u32 * calls;
    let den = BigUint::from(7u32) << w;
    let g = gcd(num.clone(), den.clone());
    format!("{}/{}", num / &g, den / &g)
}

#[test]
fn aqft_tail_exact_above_4096() {
    for w in [4097u64, 8192, 16384] {
        let want = expected_band_tail(1, w - 64, w);
        assert_eq!(tail(w, "classic"), want, "classic w={w}");
        assert_eq!(tail(w, "catalytic"), want, "catalytic w={w}");
        assert!(!tail(w, "directCT").contains("ct_tail"), "directCT w={w} is symbolic");
    }
}

#[test]
fn aqft_tail_exact_repeated_calls_above_4096() {
    let w = 5000u64;
    let reply = run(&format!(
        r#"{{"board":"qft","width":{w},"driver":"classic","m":100,"calls":7}}"#
    ));
    assert!(reply.contains(r#""ok":true"#), "refused: {reply}");
    assert_eq!(field(&reply, "tail_error_bound"), expected_band_tail(7, w - 100, w));
}

const GOLDEN: &[(u64, &str, &str)] = &[
    (2048, "classic", "38214378137233450221390976894056361568418603570038922741727937344940856109240377282951833152804491067094515726730703011287234506062783547888784546923924569599823645831706188410263432915657960491645495367954327781027547883735941610455060215591746407763173686064501898273002764977836018325978582003384992474031987860285613912699961909517136068219087070919858670597221704547747445120063324032855049687786838188841042817208934419007131460138441123752836020221278477952012104707846702822726423152660619551111497699329495476939695313692734854202315809794217402693966296230046824178464542853438027010469265419/56554760624794262776251034205172415930777179672002097056228104498168146493018809063095102470165098561455256431613321534114709228513359111916404266676284495461104035392776743160562846063181891186893100867172118244484386382624584573283216665092333298323517880241063533825053257810196865165063216698466878174663350083431919599236198705876487996615998308061821063601636159903829295837239805549762952537512309954270401306507308250375797114516527880332706470823158252654647469948243935367019024928022129816071937449516149221386330495219617747616877169041181515337201303737008151808129307337558666259338722743819354293403648"),
    (2048, "directCT", "578129775147253407250383022459407810018535133061230044321342359872738125708713607370118161061811403841849376217373743904874351312030766144610364496106712121959339015567622973046824929049446897284444428428277809557926557090944912777002360616054774873504857496556905075854948876075922981804800963580011823062048831701613954609318594349113194718260728573942604927112697825240943131492497356831723556176475806655427420873114401880845832486903498491224848895230545741348703956018744523257961723889225929917624626724682731792461900920560120101419061561946838241463299305444715284109125575651715681682980875/56554760624794262776251034205172415930777179672002097056228104498168146493018809063095102470165098561455256431613321534114709228513359111916404266676284495461104035392776743160562846063181891186893100867172118244484386382624584573283216665092333298323517880241063533825053257810196865165063216698466878174663350083431919599236198705876487996615998308061821063601636159903829295837239805549762952537512309954270401306507308250375797114516527880332706470823158252654647469948243935367019024928022129816071937449516149221386330495219617747616877169041181515337201303737008151808129307337558666259338722743819354293403648"),
    (4095, "classic", "179271896469907159827965063076114152181701200582908722899289951125218022329491901954624303061601714379015462486780004759214163572755587072361428361782408363570169341364005131879704963929032014115804891670199035051225312215868965580504654983613917165126695195055114925778002880966842733770459851046385619253988587083278518744451681228992995462144020612215431025226480184310398228710091733809636210163604373808865399728295719409409368484704371315579676217151275403404864602754033072377979893231744282835485180901541698403105090511539269868795518927513208919777322813601859148185537109693591123728579473979077451379214863266599775118170470284804331781352037845005508934709728185247571119814692621283288493356497639601889245922261942953815597601744021549576043987753850384963914440369578883801225249732589504592426227252521215634881599434655593564942095364629694478806021009591148538359487806309327771931716827757093108795276735174014870596437698704206523056139169301127861578933429417149445650612579178102083924086892893379687094661168798040585987610023149677687327150306304902000415318963625328389335461183663316398512180857585083913566873555945923979952414125519276054035538536205678701846980732956093323291077653673693/130548610176644063336469088839578047822495531130922972548029185410494238496444682106103351491874694792611263339304907854748446679773224200907904510981420659743244622067963749792545198766797964789303508751481993278297039854924714093209041835543073327187100988588225463008910506092514826139308497222949753625835867372110223473243363203773782617574947431679102933662878337055382378126996549983464276942711729444985661435789779739304312091760976484079937059387523630168626052132709386708541731318879121511033693846247952046176491626901724603229648511479207093902664811605796015693778249787551543098107824459311524327127975813239155701353216479422510951077762854283774712275289146127209750834399435634990204552421285671890598001863394891932497848814174951443974283888353891761323034110534973944356222869290441814633152908632674363248461625265370424460972859868555077000926618209364977881321455297144352040172578880737864517115838542857055091305987496487722683220434152981283406632487474499511349933650221828102214806233431957406272291133809139929145693850946027730821468296662110614102440039682125305115827113859268548134801491225565372732167372206012890760737875162801683398715834152061438891450365097717254179511280475588542550394273792"),
    (4095, "directCT", "19306204235220771057315885119499826070847011092876054081286851416526820216386381095878260561775085634907011916413425100374750456008270456772259576070881365683177912849461357969628061784505819542297447661853719547001056460989347826817773418489365396297433367367315848907738449578326408646642608459392782381289023968568906811511182070878172938818788061216063990216676777188926693343433485197630262878336890042364591923469692303221851731701732454230825009302689804000830204019351053879346216856486414282562447984522562240376843003559786769988074800327160869946188027118736466471822788386402357235019306395982844074753519607142906829070239925273516823337626091375006940144716145558987671346918547683838596431687974949995071673626271669904421122198108763364536576846907512429678529172104808395367827436282597514537530901707168523041125245338237605273081802326874792639733906156804934201649436836923973876649290584978352334531992574371408850976215747809168503448362751826306557393067140511266155632008822197392804096786810675172933923525174138621559475362682398029230692978732635884356003714409043239586818752842197456442719081636551360408196909785593206970534191107820973559740976607241395521095289489152880002683711258635/913840271236508443355283621877046334757468717916460807836204297873459669475112774742723460443122863548278843375134354983239126758412569406355331576869944618202712354475746248547816391367585753525124561260373952948079278984472998652463292848801513290309706920117578241062373542647603782975159480560648275380851071604771564312703542426416478323024632021753720535640148359387676646888975849884249938598982106114899630050528458175130184642326835388559559415712665411180382364928965706959792119232153850577235856923735664323235441388312072222607539580354449657318653681240572109856447748512860801686754771215180670289895830692674089909472515355957576657544339979986422985927024022890468255840796049444931431866948999703234186013043764243527484941699224660107819987218477242329261238773744817610493560085033092702432070360428720542739231376857592971226810019079885539006486327465554845169250187080010464281208052165165051619810869799999385639141912475414058782543039070868983846427412321496579449535551552796715503643634023701843906037936663979504019856956622194115750278076634774298717080277774877135810789797014879836943610438578957609125171605442090235325165126139611783791010839064430072240152555684020779256578963329119797852759916544"),
    (4096, "classic", "358632761622925936112420431394449700964981409205808963775204860042557740947981070361831546223978417201891478552957915227986249807333881632103681253769175242457246955353997363080442039502693820794446411078199657712897882651199900870974820962256923122891170387725641819261106507780319136391426133780635449733413396790419706728975050637255962634194812450541142661383593857546012535945597905204289609513394159217635943575563297736639783802403633138015719519273841762344917723921343580523889305020923674496198890428840985738420158735491214313208306102633124146710862660858111278578610466091744823697222759111494395290131570137798359057739536336499385315449163549983725318022289982497746493286861516820315591424338454211025087003790517144829118576987667923742448295104600943816148441255470213698629767579190219857106760325018868597621700903770073280536767451524713868023360143752813775745456748006402108514516393393966412681767007189307167927662711402807193270122576403397722096615709171478618073260201819816129180146037346507949716416462245608735541466999164442063332874880751890800830844040880247512362900263695696477619156842146636851408470126063533281979246322564864403879531433967787020915721754117127635824483385587421/261097220353288126672938177679156095644991062261845945096058370820988476992889364212206702983749389585222526678609815709496893359546448401815809021962841319486489244135927499585090397533595929578607017502963986556594079709849428186418083671086146654374201977176450926017821012185029652278616994445899507251671734744220446946486726407547565235149894863358205867325756674110764756253993099966928553885423458889971322871579559478608624183521952968159874118775047260337252104265418773417083462637758243022067387692495904092352983253803449206459297022958414187805329623211592031387556499575103086196215648918623048654255951626478311402706432958845021902155525708567549424550578292254419501668798871269980409104842571343781196003726789783864995697628349902887948567776707783522646068221069947888712445738580883629266305817265348726496923250530740848921945719737110154001853236418729955762642910594288704080345157761475729034231677085714110182611974992975445366440868305962566813264974948999022699867300443656204429612466863914812544582267618279858291387701892055461642936593324221228204880079364250610231654227718537096269602982451130745464334744412025781521475750325603366797431668304122877782900730195434508359022560951177085100788547584"),
    (4096, "directCT", "5516058352920220302095075893261304040205385908613173250217354822016061465824771559155484005625012889807508381532996965614636144393073944367371769405407695811648677095336009396207750532627373291519140275891646620214828529757037232821587550384563785576502507261987926219617786482830669130796339326822674669378878658026965867056967881102271233014968767511352339087491535980688708574335904122318913458649367811823149843729839286920284919004912431269525147432319620549947372093304999803747844593402065691410825601849634908184403003650968524188374652461010729729950633979837832708750898228720658704910996978667808286110588381464038591405894628158563304535511202547781042749696477565988153297000982219388878560525943742956252968746937918196106708695979638518187471847689781325156660579832159516870867451902840889710039329207314808468240321133425284927737956598967042390889594284289439926117504017264352158544015298062225588700236726529465888662271111140658700756457393807460191179748897411653916680450836617104266500339989008824929538424709456314518404181342477175378501222531200429975325717256209434397896361344398475200722520968734437380943300856018245220055248040189685378117312428577834173888329367360830829260119586525/261097220353288126672938177679156095644991062261845945096058370820988476992889364212206702983749389585222526678609815709496893359546448401815809021962841319486489244135927499585090397533595929578607017502963986556594079709849428186418083671086146654374201977176450926017821012185029652278616994445899507251671734744220446946486726407547565235149894863358205867325756674110764756253993099966928553885423458889971322871579559478608624183521952968159874118775047260337252104265418773417083462637758243022067387692495904092352983253803449206459297022958414187805329623211592031387556499575103086196215648918623048654255951626478311402706432958845021902155525708567549424550578292254419501668798871269980409104842571343781196003726789783864995697628349902887948567776707783522646068221069947888712445738580883629266305817265348726496923250530740848921945719737110154001853236418729955762642910594288704080345157761475729034231677085714110182611974992975445366440868305962566813264974948999022699867300443656204429612466863914812544582267618279858291387701892055461642936593324221228204880079364250610231654227718537096269602982451130745464334744412025781521475750325603366797431668304122877782900730195434508359022560951177085100788547584"),
];

/// Byte-identical to the v1.1.0 binary at or below 4096 bits (goldens recorded from it).
#[test]
fn aqft_tail_unchanged_at_or_below_4096() {
    for (w, driver, want) in GOLDEN {
        assert_eq!(&tail(*w, driver), want, "{driver} w={w}");
    }
    for w in [2048u64, 4095, 4096] {
        assert_eq!(tail(w, "catalytic"), tail(w, "classic"), "catalytic w={w}");
    }
}

// ---- geometry request, width-derived limits, range refusal ----

use serde_json::{json, Value};

fn run_json(request: Value) -> Value {
    serde_json::from_str(&run(&request.to_string())).expect("one JSON reply")
}

/// A board request at width `n`: the fixture with `n`, operand widths `[n]*k` and
/// the order-finding sizes of an `n`-bit run substituted.
fn template(board: &str, n: u32) -> Value {
    if board == "geometry" {
        return json!({"board": "geometry", "n": n});
    }
    let file = if board == "compose" { "compose_af" } else { board };
    let path = format!("{}/tests/fixtures/width/{file}.json", env!("CARGO_MANIFEST_DIR"));
    let mut req: Value = serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
    let n64 = u64::from(n);
    match board {
        "compose" | "compose_af" | "compose_hrs" => {
            req["sizes"] = json!([{"n": n, "work": n64 + 299, "rounds": 2 * n64}]);
        }
        "full" => {
            req["sizes"] = json!([{"n": n, "work": n64 + 299, "rounds": 2 * n64}]);
            req["request"].as_object_mut().unwrap().remove("widths");
        }
        _ => {
            let k = if board == "ptp" { 3 } else { 2 };
            req["request"]["widths"] = json!(vec![n; k]);
        }
    }
    req
}

fn priced(reply: &Value) -> bool {
    reply["ok"] == true
}

#[test]
fn geometry_bounds_inclusive_and_refusal() {
    for n in [128u32, 16384] {
        let r = run_json(json!({"board": "geometry", "n": n}));
        assert_eq!(r["n"], n);
        assert_eq!(r["geometry_instance"], true);
        for b in ["pp", "ptp", "full", "compose"] {
            let r = run_json(template(b, n));
            assert!(priced(&r), "{b} n={n}: {r}");
        }
    }
    for n in [127u32, 16385] {
        for b in ["geometry", "pp", "ptp", "full", "compose"] {
            let r = run_json(template(b, n));
            assert_eq!(r["ok"], false, "{b} n={n}: {r}");
            assert_eq!(r["reason"], "width_out_of_range", "{b} n={n}: {r}");
            assert_eq!(r["refusal_object"]["code"], "width_out_of_range", "{b} n={n}: {r}");
            assert_eq!(r["refusal_object"]["rule_id"], "width_out_of_range", "{b} n={n}: {r}");
            assert_eq!(r["refusal_object"]["class"], "rule", "{b} n={n}: {r}");
            assert!(
                r["refusal_object"]["message"].as_str().unwrap().contains("between 128 and 16384"),
                "{b} n={n}: {r}"
            );
            assert!(r["detail"].as_str().unwrap().contains("between 128 and 16384"), "{b} n={n}: {r}");
            assert!(r.get("bill").is_none() && r.get("evaluations").is_none(), "{b} n={n}: {r}");
        }
    }
}

#[test]
fn geometry_2048_is_board_instance() {
    let r = run_json(json!({"board": "geometry", "n": 2048}));
    assert_eq!(
        (r["data"].as_u64(), r["work"].as_u64(), r["scratch"].as_u64(), r["rounds"].as_u64()),
        (Some(2048), Some(2347), Some(4398), Some(4096))
    );
    assert_eq!(r["exponent_bits"], 4096);
    assert_eq!(r["geometry_instance"], true);
    for b in ["pp", "ptp", "compose"] {
        let r = run_json(template(b, 2048));
        let flag = if b == "compose" { &r["evaluations"][0]["geometry_instance"] } else { &r["geometry_instance"] };
        assert_eq!(flag, &json!(true), "{b}: {r}");
    }
}

#[test]
fn geometry_instance_is_false_off_the_derived_sizes() {
    // widths that are not one common n, and sizes that are not for_n(n)
    let mut pp = template("pp", 2048);
    pp["request"]["widths"] = json!([2048, 1024]);
    assert_eq!(run_json(pp)["geometry_instance"], false);
    let mut c = template("compose", 2048);
    c["sizes"][0]["work"] = json!(2348);
    assert_eq!(run_json(c)["evaluations"][0]["geometry_instance"], false);
}

#[test]
fn limits_are_derived_and_raise_only() {
    use forshor_schema::geometry::limits::*;
    assert_eq!(
        (MAX_ROOT_WIDTH, MAX_SHIFT, MAX_FF_J, MAX_INT_TOKEN_DIGITS, MAX_RATIONAL_CHARS, MAX_AF_ANGLE_BITS),
        (65536, 32768, 32768, 8192, 32768, 131072)
    );
    assert_eq!(
        (MAX_LEAF_WIDTH, MAX_SCRATCH_WIDTH, MAX_MODULUS_BITS, MAX_TREE_DEPTH, R_CAP),
        (65536, 65536, 16384, 4096, 4096)
    );
    // Each cap that already existed at 2048 is only raised.
    assert!(MAX_SHIFT >= 4096 && MAX_FF_J >= 16384 && MAX_INT_TOKEN_DIGITS >= 4096);
    assert!(MAX_RATIONAL_CHARS >= 8192 && MAX_AF_ANGLE_BITS >= 16384);
    assert!(MAX_LEAF_WIDTH >= 16384 && MAX_SCRATCH_WIDTH >= 32768 && MAX_MODULUS_BITS >= 8192);
    // decimal_digits is the digit count of 2^MAX_N.
    assert_eq!(decimal_digits as usize, (BigUint::from(1u8) << 16384usize).to_string().len());
}

#[test]
// Floats never reach the range check: the request prescan refuses them on every board.
fn non_integer_widths_are_refused_as_out_of_range() {
    let bad = [json!(-1), json!("2048"), json!(4294967296u64), json!(true),
               json!(18446744073709551616u128)];
    for w in bad {
        let r = run_json(json!({"board": "geometry", "n": w}));
        assert_eq!(r["reason"], "width_out_of_range", "geometry n={w}: {r}");
        let mut pp = template("pp", 2048);
        pp["request"]["widths"] = json!([2048, w]);
        let r = run_json(pp);
        assert_eq!(r["reason"], "width_out_of_range", "pp widths [2048, {w}]: {r}");
        let mut c = template("compose", 2048);
        c["sizes"][0]["n"] = w.clone();
        let r = run_json(c);
        assert_eq!(r["reason"], "width_out_of_range", "compose n={w}: {r}");
    }
}

fn substitute_at(n: u32) -> Value {
    let n64 = u64::from(n);
    json!({"board": "substitute", "contract_version": 1,
           "before": {"board": "compose", "contract_version": 1, "modules": {"m": "leaf"},
                      "use": {"default": "m"}, "readout": "semiclassical",
                      "sizes": [{"n": n, "work": n64 + 299, "rounds": 2 * n64}]},
           "site": "step1", "name": "alt",
           "replacement": {"terminal": true, "leaf_method": "signed"}})
}

#[test]
fn substitute_requests_follow_the_width_range() {
    for n in [127u32, 16385] {
        let r = run_json(substitute_at(n));
        assert_eq!(r["reason"], "width_out_of_range", "n={n}: {r}");
    }
    let r = run_json(substitute_at(128));
    assert_ne!(r["reason"], "width_out_of_range", "{r}");
    assert_eq!(r["ok"], true, "{r}");
    // a replacement that carries its own sizes is checked too
    let mut s = substitute_at(128);
    s["replacement"]["sizes"] = json!([{"n": 127, "work": 426, "rounds": 253}]);
    assert_eq!(run_json(s)["reason"], "width_out_of_range");
}

// ---- band dispatch keyed by the run's root width ----

/// One k = 2 phase-product band at `threshold`.
fn pp_band(threshold: u64) -> String {
    format!(
        r#"{{"threshold":{threshold},"k":2,"points":[[false,0],[false,-1],[false,1]],"ops":[[4,0],[2,1],[3,0,1,0,0],[4,0],[2,1],[3,0,1,0,0],[3,0,1,0,0],[4,0],[3,0,1,1,0]]}}"#
    )
}

/// Price a phase-product request with the given band thresholds at root width `root`;
/// returns the `calls` and `bill` fields of the reply.
fn price_pp(thresholds: &[u64], root: u64) -> (String, String) {
    let bands: Vec<String> = thresholds.iter().map(|&t| pp_band(t)).collect();
    let req = format!(
        r#"{{"board":"pp","request":{{"mode":"PhaseProduct","bands":[{}],"exact_widths":true,"widths":[{root},{root}]}}}}"#,
        bands.join(",")
    );
    let reply = run(&req);
    assert!(reply.contains(r#""ok":true"#), "refused: {reply}");
    let v: serde_json::Value = serde_json::from_str(&reply).unwrap();
    (v["product"]["calls"].to_string(), v["bill"].to_string())
}

#[test]
fn band_dispatch_above_2048_follows_the_root_width() {
    // Each k = 2 call makes 3 child calls of about half the width. At root 4096 the 5000 band is
    // out of reach, so the 3000 band takes the root and its children (about 2049) fall to the
    // leaf: 1 + 3 = 4 calls. At root 8192 the 5000 band takes the root and its children (about
    // 4097) take the 3000 band, whose children are leaves: 1 + 3 + 9 = 13 calls.
    assert_eq!(price_pp(&[5000, 3000], 4096).0, "\"4\"");
    assert_eq!(price_pp(&[5000, 3000], 8192).0, "\"13\"");
}

#[test]
fn guard_reconcile_runs_above_2048() {
    let reply = run_json(template("pp", 4096));
    assert!(priced(&reply), "{reply}");
    assert_eq!(reply["guard_reconciled"], true, "{reply}");
}

#[test]
fn rules_table_carries_width_rows() {
    use forshor_schema::geometry::limits::*;
    let listing = std::process::Command::new(binary()).args(["rules", "--json"]).output().unwrap();
    let doc: Value = serde_json::from_slice(&listing.stdout).unwrap();
    let rows = doc["rules"].as_array().unwrap();
    let row = |id: &str| rows.iter().find(|r| r["id"] == id).unwrap_or_else(|| panic!("no row {id}"));
    let w = row("width_out_of_range");
    assert_eq!(w["class"], "rule");
    assert!(w["message"].as_str().unwrap().contains("between 128 and 16384"));
    let limits: [(&str, u64); 12] = [
        ("max_root_width", MAX_ROOT_WIDTH), ("max_shift", MAX_SHIFT), ("max_ff_j", MAX_FF_J),
        ("max_int_token_digits", MAX_INT_TOKEN_DIGITS as u64), ("max_rational_chars", MAX_RATIONAL_CHARS as u64),
        ("max_af_angle_bits", MAX_AF_ANGLE_BITS), ("max_leaf_width", MAX_LEAF_WIDTH),
        ("max_scratch_width", MAX_SCRATCH_WIDTH), ("max_modulus_bits", MAX_MODULUS_BITS),
        ("max_tree_depth", MAX_TREE_DEPTH), ("r_cap", R_CAP), ("decimal_digits", decimal_digits),
    ];
    for (id, v) in limits {
        let r = row(id);
        assert_eq!(r["class"], "limit", "{id}");
        assert_eq!(r["value"], v.to_string(), "{id}");
        assert_eq!(r["rankable"], false, "{id}");
        assert!(r.get("lean").is_none(), "{id}");
    }
}

// ---- parser and compose caps from shared geometry ----

fn refused(reply: &Value) -> bool {
    reply["ok"] == false
}

fn pp_with_shift(shift: u64) -> Value {
    json!({
        "board": "pp",
        "request": {
            "mode": "PhaseProduct",
            "exact_widths": true,
            "overflow": "shave",
            "widths": [2048, 2048],
            "bands": [{
                "threshold": 2048,
                "k": 2,
                "points": [[false, 0], [false, -1], [false, 1]],
                "ops": [
                    [0, 1, shift],
                    [1, 1, shift],
                    [4, 0],
                    [2, 1],
                    [3, 0, 1, 0, 0],
                    [4, 0],
                    [2, 1],
                    [3, 0, 1, 0, 0],
                    [3, 0, 1, 0, 0],
                    [4, 0],
                    [3, 0, 1, 1, 0]
                ]
            }]
        }
    })
}

fn compose_selective_kick(n: u32) -> Value {
    let n64 = u64::from(n);
    let modulus = ((BigUint::from(1u32) << (n - 1)) + 1u32).to_string();
    json!({
        "board": "compose",
        "contract_version": 1,
        "modules": {"m": "leaf"},
        "use": {"default": "m"},
        "readout": "semiclassical",
        "sizes": [{"n": n, "work": n64 + 299, "rounds": 1}],
        "transforms": {
            "modulus": modulus,
            "base": "2",
            "selective_kick": {"step1": {"max_gradient_bits": 24}}
        }
    })
}

fn component_probe(width: u64) -> Value {
    json!({
        "board": "component",
        "component": "adder",
        "width": width,
        "adder": "cuccaro"
    })
}

#[test]
fn int_token_16384_bit_accepted_8193_digits_refused() {
    let m = (BigUint::from(1u32) << 16383u32) + 1u32;
    let r = run_json(serde_json::from_str(&format!(r#"{{"board":"pp","m":{m}}}"#)).unwrap());
    assert_eq!(r["reason"], "unknown_field", "4933-digit token parsed: {r}");
    let too_long = format!(r#"{{"board":"pp","m":1{}}}"#, "0".repeat(8192));
    let r: Value = serde_json::from_str(&run(&too_long)).unwrap();
    assert_eq!(r["reason"], "invalid_or_duplicate_json", "{r}");
}

#[test]
fn ff_j_bounds() {
    let mut body = Vec::with_capacity(32_769);
    for _ in 0..32_768 {
        body.push(json!({"op": "measureReset", "q": 0}));
    }
    body.push(json!({"op": "ffPhase", "q": 0, "j": 32_768}));
    let make_req = |body: Vec<Value>, num_meas: u64| {
        let mut req = template("compose", 128);
        req.as_object_mut().unwrap().remove("fourier");
        req["mlowgate"] = json!({
            "schema": "forshor.mlowgate/v1",
            "bit_order": "lsb_first",
            "angle_unit": "pi",
            "record": "rec[i] = outcome (0 or 1) of the i-th measureReset node executed (absolute slot, oldest first, 0-based); each measureReset appends one slot",
            "ff_angle_rule": "ffPhase(q, j) applies Phase(q, theta) with theta = -(sum_{i=0}^{j-1} rec[i] / 2^(j-i)) in units of pi (a dyadic rational; a missing slot counts as 0)",
            "num_measurements": num_meas,
            "meta": {"control": 0, "rounds": num_meas},
            "circuit": {"op": "seq", "body": body}
        });
        req
    };
    let ok_reply = run_json(make_req(body, 32_768));
    assert!(priced(&ok_reply), "j=32768 failed: {ok_reply}");
    let bad_reply = run_json(make_req(vec![json!({"op": "ffPhase", "q": 0, "j": 32_769})], 0));
    assert_eq!(bad_reply["reason"], "mlowgate_ff_j_limit", "{bad_reply}");
}

#[test]
fn shift_bounds() {
    assert!(priced(&run_json(pp_with_shift(32_768))));
    assert!(refused(&run_json(pp_with_shift(32_769))));
}

#[test]
fn compose_modulus_16384_bits_with_selective_kick_priced() {
    let r = run_json(compose_selective_kick(16384));
    assert!(priced(&r), "{r}");
}

#[test]
fn component_probe_accepts_n_up_to_max() {
    assert!(priced(&run_json(component_probe(16384))));
    let r = run_json(component_probe(16385));
    assert!(refused(&r), "{r}");
    assert_eq!(r["reason"], "component_width", "{r}");
}

#[test]
fn scratch_width_of_16384_accepted() {
    let r = run_json(template("compose", 16384));
    assert!(priced(&r), "{r}");
}

// ---- legacy full-board accounting ------------------------------------------------------------

const LEGACY_DIR: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/width/legacy");

fn legacy_request(name: &str) -> String {
    std::fs::read_to_string(format!("{LEGACY_DIR}/{name}.request.json"))
        .unwrap_or_else(|e| panic!("{name}: {e}"))
        .trim()
        .to_string()
}

/// `request` with the board's `sizes` declared for modulus width `n` (the standard geometry).
fn with_sizes(request: &str, n: u64) -> String {
    let (work, rounds) = (n + 299, 2 * n);
    let body = request.strip_suffix('}').expect("request object");
    format!(r#"{body},"sizes":[{{"n":{n},"work":{work},"rounds":{rounds}}}]}}"#)
}

/// `reply` without its two fields that name the build and the input bytes (`edition`, the digest
/// of the built source, and `input_sha256`, the digest of the request line): everything else is
/// the priced answer and is compared byte for byte.
fn priced_answer(reply: &str) -> String {
    let mut out = reply.to_string();
    for key in ["\"edition\":\"", "\"input_sha256\":\""] {
        let start = out.find(key).unwrap_or_else(|| panic!("no {key} in {reply}"));
        let end = start + key.len() + out[start + key.len()..].find('"').unwrap() + 1;
        let end = if out[end..].starts_with(',') { end + 1 } else { end };
        out.replace_range(start..end, "");
    }
    out
}

/// The `"bill":{..}` object of a reply.
fn bill_of(reply: &str) -> &str {
    object_of(reply, "bill")
}

/// The `"key":{..}` member of a JSON text, by brace matching (the strings here carry no braces).
fn object_of<'a>(reply: &'a str, key: &str) -> &'a str {
    let start = reply.find(&format!("\"{key}\":{{")).unwrap_or_else(|| panic!("no {key} in {reply}"));
    let mut depth = 0usize;
    for (i, c) in reply[start..].char_indices() {
        match c {
            '{' => depth += 1,
            '}' => {
                depth -= 1;
                if depth == 0 {
                    return &reply[start..start + i + 1];
                }
            }
            _ => {}
        }
    }
    panic!("unterminated {key} in {reply}")
}

/// The reply the v1.1.0 binary gave for the same request at n = 2048: the whole reply, byte for
/// byte, with the width left to its default, and the whole bill with the width declared (a declared
/// width is echoed in the reply's binding, which the default reply has no such field for).
fn assert_legacy_2048_identical(names: &[&str]) {
    for name in names {
        let want = std::fs::read_to_string(format!("{LEGACY_DIR}/{name}.reply")).unwrap();
        let want = priced_answer(want.trim_end());
        let request = legacy_request(name);
        assert_eq!(priced_answer(&run(&request)), want, "{name}: default width");
        let declared = run(&with_sizes(&request, 2048));
        assert_eq!(bill_of(&declared), bill_of(&want), "{name}: n = 2048");
    }
}

#[test]
fn legacy_hrs_2048_identical() {
    assert_legacy_2048_identical(&["hrs"]);
}

#[test]
fn legacy_census_2048_identical() {
    assert_legacy_2048_identical(&["census"]);
}

#[test]
fn legacy_kicks_2048_identical() {
    assert_legacy_2048_identical(&["kicks", "kicks_shave"]);
}

#[test]
fn legacy_j5hybrid_2048_identical() {
    assert_legacy_2048_identical(&["j5hybrid"]);
}

#[test]
fn legacy_borrow_2048_identical() {
    assert_legacy_2048_identical(&["borrow"]);
}

#[test]
fn legacy_grow_2048_identical() {
    assert_legacy_2048_identical(&["grow"]);
}

#[test]
fn legacy_sliced_2048_identical() {
    assert_legacy_2048_identical(&["sliced"]);
}

#[test]
fn legacy_rounds_2048_identical() {
    assert_legacy_2048_identical(&["rounds"]);
}

/// The unsigned integer after `"key":` in a flat or nested reply (first occurrence).
fn number_after(reply: &str, key: &str) -> u64 {
    let pat = format!("\"{key}\":");
    let start = reply.find(&pat).unwrap_or_else(|| panic!("no {key} in {reply}")) + pat.len();
    reply[start..]
        .chars()
        .take_while(char::is_ascii_digit)
        .collect::<String>()
        .parse()
        .unwrap_or_else(|_| panic!("{key} is not an integer in {reply}"))
}

#[test]
fn legacy_full_board_prices_any_n() {
    let mut last = 0;
    for n in [128u64, 4096, 16384] {
        let reply = run(&with_sizes(&legacy_request("hrs"), n));
        assert!(reply.contains(r#""ok":true"#), "n = {n}: {reply}");
        let q = number_after(&reply, "Q");
        assert!(q > last, "Q must grow with n: n = {n}, Q = {q}, previous {last}");
        last = q;
    }
}

/// The full-board request `name` with its `sizes` replaced by `sizes_json` (a JSON array text).
fn with_raw_sizes(name: &str, sizes_json: &str) -> String {
    let request = legacy_request(name);
    let body = request.strip_suffix('}').expect("request object");
    format!(r#"{body},"sizes":{sizes_json}}}"#)
}

fn assert_priced_at(name: &str, widths: &[u64]) {
    for &n in widths {
        let reply = run(&with_sizes(&legacy_request(name), n));
        assert!(reply.contains(r#""ok":true"#), "{name} n = {n}: {reply}");
        assert!(number_after(bill_of(&reply), "Q") > 0, "{name} n = {n}");
    }
}

#[test]
fn legacy_hrs_catalytic_2048_identical() {
    assert_legacy_2048_identical(&["hrs_catalytic"]);
}

#[test]
fn legacy_catalytic_steps_price_at_other_widths() {
    // The catalytic error grid is the run's scratch width, not the 2048 board's.
    assert_priced_at("hrs_catalytic", &[128, 4096, 16384]);
    assert_priced_at("grow", &[128, 4096, 16384]);
}

#[test]
fn legacy_controlled_steps_price_at_other_widths() {
    // Round numerators and orbit multiplicities are sized by the run's width, so controlled kick and
    // catalytic steps price across the entire supported range [128, 16384].
    assert_priced_at("kicks", &[128, 256, 512, 1024, 2048, 4096, 8192, 16384]);
    assert_priced_at("rounds", &[128, 256, 512, 1024, 2048, 4096, 8192, 16384]);
    assert_priced_at("sliced", &[128, 4096, 16384]);
}

#[test]
fn legacy_shave_routes_price_at_other_widths() {
    for name in ["borrow", "j5hybrid", "kicks_shave"] {
        assert_priced_at(name, &[128, 2048, 4096, 16384]);
    }
}

#[test]
fn legacy_sizes_is_a_full_board_field() {
    let module = object_of(&legacy_request("hrs"), "request")
        .strip_prefix("\"request\":")
        .unwrap()
        .to_string();
    for board in ["pp", "ptp"] {
        let request = format!(
            r#"{{"board":"{board}","request":{module},"sizes":[{{"n":2048,"work":2347,"rounds":4096}}]}}"#
        );
        let reply = run(&request);
        assert!(reply.contains(r#""reason":"unknown_field""#), "{board}: {reply}");
        assert!(reply.contains(r#""unknown_field":"sizes""#), "{board}: {reply}");
    }
}

#[test]
fn legacy_sizes_must_name_the_geometry() {
    for (what, sizes) in [
        ("work", r#"[{"n":4096,"work":4396,"rounds":8192}]"#),
        ("rounds", r#"[{"n":4096,"work":4395,"rounds":8191}]"#),
        ("extra key", r#"[{"n":4096,"work":4395,"rounds":8192,"x":1}]"#),
        ("missing key", r#"[{"n":4096,"work":4395}]"#),
        ("two entries", r#"[{"n":4096,"work":4395,"rounds":8192},{"n":4096,"work":4395,"rounds":8192}]"#),
        ("not an array", r#"{"n":4096,"work":4395,"rounds":8192}"#),
    ] {
        let reply = run(&with_raw_sizes("hrs", sizes));
        assert!(reply.contains(r#""ok":false"#), "{what}: {reply}");
        assert!(reply.contains(r#""reason":"sizes""#), "{what}: {reply}");
    }
    // A size that is not an integer is refused before pricing.
    let reply = run(&with_raw_sizes("hrs", r#"[{"n":"4096","work":4395,"rounds":8192}]"#));
    assert!(reply.contains(r#""ok":false"#), "{reply}");
    // The matching entry is priced.
    let reply = run(&with_raw_sizes("hrs", r#"[{"n":4096,"work":4395,"rounds":8192}]"#));
    assert!(reply.contains(r#""ok":true"#), "{reply}");
}

// ---- width battery, n-only invariance, baseline Q and runner limits ---------------------------

fn eval_scope(reply: &Value) -> &Value {
    if reply["board"] == "compose" {
        &reply["evaluations"][0]
    } else {
        reply
    }
}

fn q(reply: &Value) -> u64 {
    if reply["board"] == "compose" {
        reply["evaluations"][0]["instances"][0]["Q_live"]
            .as_u64()
            .unwrap()
    } else {
        reply["bill"]["Q"].as_u64().unwrap()
    }
}

fn compose_with_modulus(n: u32, m: BigUint) -> Value {
    let n64 = u64::from(n);
    let mut req = template("compose_af", n);
    req["sizes"] = json!([{"n": n, "work": n64 + 299, "rounds": 2 * n64}]);
    req["transforms"] = json!({
        "modulus": m.to_string(),
        "catalytic": {"step2": {"max_error": "2e-7"}}
    });
    req
}

fn strip_echo(v: &Value) -> Value {
    match v {
        Value::Object(map) => {
            let mut out = serde_json::Map::new();
            for (k, val) in map {
                if matches!(
                    k.as_str(),
                    "modulus" | "N" | "base" | "a" | "input_sha256" | "binding_sha256" | "plan_sha256"
                ) {
                    continue;
                }
                out.insert(k.clone(), strip_echo(val));
            }
            Value::Object(out)
        }
        Value::Array(arr) => Value::Array(arr.iter().map(strip_echo).collect()),
        other => other.clone(),
    }
}

fn time_rss(request: Value) -> (f64, u64) {
    let start = std::time::Instant::now();
    let mut child = Command::new("/usr/bin/time")
        .args(["-l", &binary(), "--clean"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn /usr/bin/time");
    child
        .stdin
        .take()
        .unwrap()
        .write_all(format!("{request}\n").as_bytes())
        .unwrap();
    let out = child.wait_with_output().unwrap();
    let secs = start.elapsed().as_secs_f64();
    let stdout = String::from_utf8(out.stdout).unwrap();
    let reply: Value = serde_json::from_str(stdout.lines().last().unwrap()).unwrap();
    assert!(priced(&reply), "refused: {reply}");
    let stderr = String::from_utf8_lossy(&out.stderr);
    let rss_bytes: u64 = stderr
        .lines()
        .find(|l| l.contains("maximum resident set size"))
        .and_then(|l| l.split_whitespace().next())
        .and_then(|tok| tok.parse().ok())
        .unwrap_or(0);
    (secs, rss_bytes / (1024 * 1024))
}

#[test]
fn positive_controls_every_board() {
    for n in [128u32, 256, 512, 1024, 2048, 3072, 4096, 8192, 16384] {
        for b in ["pp", "ptp", "full", "compose_af", "compose_hrs"] {
            let r = run_json(template(b, n));
            assert!(priced(&r), "{b} n={n}: {r}");
            let scope = eval_scope(&r);
            assert_eq!(scope["geometry_instance"], true, "{b} n={n}: {r}");
            assert_eq!(
                scope["order_finding_board"]
                    .as_bool()
                    .or(scope["board_operands"].as_bool()),
                Some(n == 2048),
                "{b} n={n}: {r}"
            );
        }
    }
}

#[test]
fn v110_baseline_q() {
    assert_eq!(q(&run_json(template("compose_af", 2048))), 8944);
    assert_eq!(q(&run_json(template("compose_af", 16384))), 66303);
    assert_eq!(q(&run_json(template("compose_hrs", 2048))), 10595);
    assert_eq!(q(&run_json(template("compose_hrs", 16384))), 82281);
    assert_eq!(q(&run_json(template("pp", 2048))), 4300);
    assert_eq!(q(&run_json(template("pp", 16384))), 33178);
    assert_eq!(q(&run_json(template("ptp", 2048))), 7578);
    assert_eq!(q(&run_json(template("ptp", 16384))), 51870);
}

#[test]
fn price_independent_of_modulus() {
    for n in [128u32, 2048, 16384] {
        let a = run_json(compose_with_modulus(n, (BigUint::from(1u32) << (n - 1)) + 1u32));
        let b = run_json(compose_with_modulus(n, (BigUint::from(1u32) << n) - 1u32));
        assert!(priced(&a) && priced(&b), "n={n}: a={a} b={b}");
        assert_eq!(strip_echo(&a), strip_echo(&b), "n={n}");
    }
}

#[test]
fn negative_controls() {
    assert!(refused(&run_json(compose_with_modulus(
        2048,
        BigUint::from(1u32) << 2047u32
    ))));
}

#[test]
fn runner_limits_16384() {
    for b in ["pp", "ptp", "full", "compose_af", "compose_hrs"] {
        let (s, mb) = time_rss(template(b, 16384));
        assert!(s < 5.0 && mb < 512, "{b}: {s:.3}s, {mb} MB");
    }
}
