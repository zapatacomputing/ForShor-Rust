//! Typed structural decisions for the G1 method planner. Pricing qualifications
//! (including numerical error bounds and site coverage) are separate evidence.
#![forbid(unsafe_code)]
use vstd::prelude::*;

verus! {

// Boards: 0 PP, 1 PTP, 2 order finding. Data arity is independent of a
// participant's board name. The product options (tree, sliced adds, shave)
// price on both product boards; scratch negation is a product-board option.
pub fn board_ok(board:u8, triple:bool, tree:bool, scratch_negation:bool, sliced:bool, shave:bool)
    -> (ok:bool)
    ensures ok <==> (board <= 2 && (triple == (board==1)) && !(board==2 && scratch_negation)),
{
    let _ = (tree, sliced, shave);
    if board>2 || triple != (board==1) {return false;}
    !(board==2 && scratch_negation)
}

// An ancilla-free walk on every node has no adds to slice and no negation to
// hold in scratch: both fields are dropped, so the same circuit has one
// spelling. A walk with any growing node keeps them for those nodes.
pub fn canonical_shave_fields(all_shave:bool, scratch:bool, sliced:bool) -> (r:(bool, bool))
    ensures
        all_shave ==> (r.0 == false && r.1 == false),
        !all_shave ==> (r.0 == scratch && r.1 == sliced),
{
    if all_shave {(false, false)} else {(scratch, sliced)}
}

// A tree that spells the band walk itself prices, on a walk that shaves every
// node, as the walk without a tree: it is dropped, so the circuit has one
// spelling. A growing walk keeps it (an explicit growing node hands its
// children narrower widths, a different circuit).
pub fn canonical_shave_tree(all_shave:bool, spells_band_walk:bool) -> (keep:bool)
    ensures keep <==> !(all_shave && spells_band_walk),
{
    !(all_shave && spells_band_walk)
}

// Tags: 0 absent, 1 explicit Ross–Selinger, 2 fallback, 3 mixed, 4 direct.
// Other nonzero leaf/step tags designate a special construction, never a
// substitution of the global rotation method for a selected leaf.
pub fn resolve(site:u8, leaf:u8, global:u8) -> (method:u8)
    ensures
        method != 0,
        site != 0 ==> method == site,
        site == 0 && leaf != 0 ==> method == leaf,
        site == 0 && leaf == 0 && global != 0 ==> method == global,
        site == 0 && leaf == 0 && global == 0 ==> method == 1,
{
    if site!=0 {site} else if leaf!=0 {leaf} else if global!=0 {global} else {1}
}

// Product twiddles in native QFTs can inherit a leaf. The B2 family
// selector excludes nondefault methods only, unlike an explicit step.
pub fn twiddle(site:u8, leaf:u8, global:u8) -> (m:u8)
    ensures
        leaf==9 && site<=1 ==> m==9,
        site>1 ==> m==site,
        site==1 && leaf!=9 ==> m==1,
        site==0 && leaf!=0 ==> m==leaf,
        site==0 && leaf==0 ==> m==(if global==0 {1u8} else {global}),
{
    if leaf==9 && site<=1 {9} else {resolve(site,leaf,global)}
}

// Recycling requires isolation, restoration, and causal feedback, independent
// of which arithmetic implementation discharged these obligations.
pub fn readout_ok(measured:bool, has_exponent_choice:bool, restored:bool,
                  uses_other_exponents:bool, feedback_ready:bool) -> (ok:bool)
    ensures ok <==> restored && (!measured ||
        (!has_exponent_choice && !uses_other_exponents && feedback_ready)),
{
    restored && (!measured || (!has_exponent_choice && !uses_other_exponents && feedback_ready))
}

pub fn exponent_owner(measured:bool, site:u8, leaf:u8, global:u8) -> (owner:Option<u8>)
    ensures owner.is_none() == measured,
            !measured ==> owner.is_some() && owner.unwrap()!=0,
            !measured && site!=0 ==> owner==Some(site),
            !measured && site==0 && leaf>=5 ==> owner==Some(leaf),
            !measured && site==0 && leaf<5 ==> owner==Some(if global==0 {1u8} else {global}),
{
    // A selected shell can change the twiddle construction. The default
    // arithmetic *rotation method* does not own the exponent register.
    let shell=if leaf>=5 {leaf}else{0u8};
    if measured { None } else { Some(resolve(site,shell,global)) }
}

// A serial body can share temporaries between arithmetic and the final IQFT.
// The measured run allocates one exponent and no IQFT workspace.
pub fn live_width(body:u64, rounds:u64, body_extra:u64, iqft_extra:u64, measured:bool)
    -> (out:Option<(u64,u64)>)
    ensures out.is_some() ==> ({
        &&& rounds>1
        &&& out.unwrap().0==body+if measured {1int}else{rounds as int}
        &&& out.unwrap().1==if measured || body_extra>=iqft_extra {body_extra}else{iqft_extra}
        &&& out.unwrap().0+out.unwrap().1<=u64::MAX
    }),
{
    if rounds<2 {return None;}
    let exponent=if measured {1u64}else{rounds};
    if body>u64::MAX-exponent {return None;}
    let registers=body+exponent;
    let peak=if measured || body_extra>=iqft_extra {body_extra}else{iqft_extra};
    if peak>u64::MAX-registers {return None;}
    Some((registers,peak))
}

// QFT families 0=data, 1=work, 2=scratch, 3=comparator, 4=exponent.
pub fn active(role:u8, measured:bool, hybrid:bool) -> (yes:bool)
    ensures yes <==> role < 2 || role==2 && !hybrid || role==3 && hybrid || role==4 && !measured,
{
    match role {0|1=>true,2=>!hybrid,3=>hybrid,4=>!measured,_=>false}
}

pub fn family_ok(role:u8, measured:bool, hybrid:bool,
                 catalytic:bool, method:u8) -> (valid:bool)
    ensures valid <==> ((role < 2 || role==2 && !hybrid || role==3 && hybrid || role==4 && !measured)
        && !(catalytic && method>1) && method<=4),
{
    active(role,measured,hybrid) && (!catalytic || method<=1) && method<=4
}

pub fn kick_ok(step:u8, bits:u32) -> (valid:bool)
    ensures valid <==> (step==1 || step==2 || step==4 || step==5) && 4<=bits<=32,
{
    (step==1 || step==2 || step==4 || step==5) && bits>=4 && bits<=32
}

// Powers keep their original exponent-bit labels. A one-wire recycled
// transcript starts at the highest power; its other direction is not causal.
pub fn power_index(rounds:u32, position:u32, descending:bool, measured:bool) -> (r:Option<u32>)
    ensures r.is_some() <==> (position<rounds && (!measured || descending)),
            r.is_some() ==> r.unwrap()<rounds,
            r.is_some() && descending ==> r.unwrap()+position+1==rounds,
            r.is_some() && !descending ==> r.unwrap()==position,
{
    if position>=rounds || (measured && !descending) {return None;}
    if descending {Some(rounds-1-position)} else {Some(position)}
}

// Clean product, clean control-product word, serial carry-only shift.
// All operands remain live; the resident gradient is charged separately.
// Totalized with zero erased `requires` (V-01): returns 0 outside domain.
pub fn controlled_extra(width:u32, right:u32, gradient:u32) -> (extra:u64)
    ensures
        (width == 0 || right == 0 || right > width || gradient == 0 || gradient > 32) ==> extra == 0,
        (width > 0 && 0 < right <= width && 1 <= gradient <= 32) ==>
            extra==width+if 2*right+1>=width+gradient-1 {2*right+1} else {width+gradient-1},
{
    if width == 0 || right == 0 || right > width || gradient == 0 || gradient > 32 {
        return 0;
    }
    let n=width as u64;
    let shell=2*(right as u64)+1;
    let shift=n+(gradient as u64)-1;
    n+if shell>=shift {shell} else {shift}
}

// The postprocessor's final check does not trust which classical procedure
// found the candidate divisor, or assume it came from a minimal period.
pub fn proper_divisor(n:u64, d:u64) -> (ok:bool)
    ensures ok <==> (1<d<n && n%d==0),
{
    d>1 && d<n && n%d==0
}

pub fn factor_event(strict:bool, minimal:bool, n:u64, d:u64) -> (ok:bool)
    ensures ok <==> ((!strict || minimal) && 1<d<n && n%d==0),
{
    (!strict || minimal) && proper_divisor(n,d)
}

// An integer weight partition avoids classifying tiny nonzero masses by
// an epsilon. Inputs refer to disjoint outcomes of one normalized experiment.
pub fn add_mass(sum:u128, next:u128, total:u128) -> (r:Option<u128>)
    ensures r.is_some() <==> sum+next<=total,
            r.is_some() ==> r.unwrap()==sum+next,
{
    if sum>total || next>total-sum {None} else {Some(sum+next)}
}

// F1: one uncontrolled CP tap has three phase rotations. In units
// 1/(400 R), every retained rotation keeps two, every removed rotation
// contributes one to the approximation and one to shared preparation.
pub fn tap_budget(rotations:u64,taps:u64) -> (plan:Option<(u64,u64,u64,u64)>)
    ensures plan.is_some() <==> (0<rotations && rotations<=u64::MAX/400 && 3*taps<=rotations),
            plan.is_some() ==> ({
                let (remaining,rounding,preparation,denominator)=plan.unwrap();
                &&& remaining+3*taps==rotations
                &&& rounding==3*taps && preparation==rounding
                &&& denominator==400*rotations
                &&& (2*remaining+rounding+preparation)*200==denominator
            }),
{
    if rotations==0 || rotations>u64::MAX/400 || taps>rotations/3 {return None;}
    let removed=3*taps;
    Some((rotations-removed,removed,removed,400*rotations))
}

// The rational test in the caller uses |a/d - k/2^cap|. These integer
// factors are exact: 44*400*R * |a*2^cap - k*d| <= 7*2^cap * d.
pub fn grid_factor(rotations:u64, denominator:u64) -> (out:Option<(u128,u128)>)
    ensures out.is_some() <==> (rotations>0 && denominator>0),
            out.is_some() ==> out.unwrap().0==17600*rotations && out.unwrap().1==7*denominator,
{
    if rotations==0 || denominator==0 {return None;}
    Some((17600*(rotations as u128),7*(denominator as u128)))
}

pub fn kick_charge(bits:u32) -> (t:u64)
    ensures bits==0 ==> t==0, bits>0 ==> t==4*(bits-1),
{
    if bits==0 {0} else {4*((bits-1) as u64)}
}

pub fn merge_gradient(current:u32,bits:u32,uses:u64) -> (width:u32)
    ensures width>=current, uses>0 ==> width>=bits,
        width==if uses==0 || current>=bits {current} else {bits},
{
    if uses>0 && bits>current {bits} else {current}
}

// A B route replaces only the scaled member. Non-scaled members retain
// independent rotation sites. Hybrid-only fields still require the topology.
pub fn hybrid_ok(hybrid:bool, has_step3:bool, has_cuts:bool, route_b:bool) -> (valid:bool)
    ensures valid <==> ((!has_step3 && !has_cuts && !route_b) || hybrid),
{
    hybrid || (!has_step3 && !has_cuts && !route_b)
}

// Origination is a property of the pinned release, not the existence of a
// digest field in the input. Compare the entire program and product settings.
pub fn same(a:&[u8], b:&[u8]) -> (equal:bool)
    ensures equal == (a@ == b@),
{
    if a.len()!=b.len() {return false;}
    let mut i=0usize;
    while i<a.len()
        invariant i<=a.len()==b.len(), forall |j:int| 0<=j<i ==> a[j]==b[j],
        decreases a.len()-i,
    {
        if a[i]!=b[i] {return false;}
        i+=1;
    }
    assert(a@ =~= b@);
    true
}

pub fn parent_ok(published:bool, pair:bool, requested:&[u8], registered:&[u8],
                 chosen:&[u8], inherited:&[u8]) -> (ok:bool)
    ensures ok <==> published && pair && requested@ == registered@ && chosen@ == inherited@,
{
    published && pair && same(requested,registered) && same(chosen,inherited)
}

// Scan canonical positive decimal coefficients. A width of 60 digits needs
// more than u128: compare decimal lengths, never a binary float.
pub fn ceiling(digits:&[u8], scale:u32) -> (valid:bool)
    ensures valid <==> (1 <= scale <= 60 && 0 < digits.len() <= scale && digits[0]!=48 &&
                       (forall |i:int| 0<=i<digits.len() ==> 48<= #[trigger] digits[i]<=57)),
{
    if scale==0 || scale>60 || digits.len()==0 || digits.len()>scale as usize || digits[0]==48 {return false;}
    let mut i=0usize;
    while i<digits.len()
        invariant i<=digits.len(), forall |j:int| 0<=j<i ==> 48<= #[trigger] digits[j]<=57,
        decreases digits.len()-i,
    {
        if digits[i]<48 || digits[i]>57 {return false;}
        i+=1;
    }
    true
}

pub open spec fn sum(xs:Seq<u64>,n:nat) -> int
    recommends n<=xs.len(),
    decreases n,
{
    if n==0 {0} else {sum(xs,(n-1) as nat)+xs[n-1]}
}

fn aggregate(xs:&[u64]) -> (out:Option<u64>)
    ensures out.is_some() ==> out.unwrap()==sum(xs@,xs@.len()),
{
    let mut i=0usize;
    let mut total=0u64;
    while i<xs.len()
        invariant i<=xs.len(), total==sum(xs@,i as nat),
        decreases xs.len()-i,
    {
        if total>u64::MAX-xs[i] {return None;}
        total+=xs[i];
        i+=1;
    }
    Some(total)
}

// Replace an inclusive term by a new per-call charge. Counts are exact;
// neither overflow nor an absent subtraction is a zero-priced component.
pub fn replace(total:u64, old:u64, per_call:u64, calls:u64) -> (out:Option<u64>)
    ensures out.is_some() <==> (calls>0 && total>=old && total-old+per_call*calls<=u64::MAX),
            out.is_some() ==> out.unwrap()==total-old+per_call*calls,
{
    if calls==0 || total<old {return None;}
    assert(0<=per_call*calls<=u128::MAX) by(nonlinear_arith)
        requires 0<=per_call<=u64::MAX, 0<=calls<=u64::MAX;
    let added=(per_call as u128)*(calls as u128);
    let kept=total-old;
    if added>(u64::MAX-kept) as u128 {return None;}
    Some(kept+added as u64)
}

// Site-excess accounting deliberately retains the reference high water mark.
// Workspace at mutually exclusive replacement sites is shared; the
// catalyst is persistent and is added to the peak exactly once.
pub fn peak(original:u64, registers:u64, workspace:u64, catalyst:u64) -> (out:Option<u64>)
    ensures out.is_some() ==> ({
        &&& registers<=original
        &&& out.unwrap()==(if original>=registers+workspace {original as int}
                          else {registers+workspace})+catalyst
    }),
{
    if registers>original || workspace>u64::MAX-registers {return None;}
    let site=registers+workspace;
    let high=if site>original {site} else {original};
    if high>u64::MAX-catalyst {return None;}
    Some(high+catalyst)
}

// Pinned coherent template terms include the complete exponent inverse QFT
// once. The measured path removes that row and adds m-1 feedback rotations.
pub fn assemble(bases:&[u64], rotations:&[u64], iqft:usize, rounds:u64,
                registers:u64, extra:u64, measured:bool) -> (out:Option<(u64,u64,u64)>)
    ensures out.is_some() ==> ({
        &&& 1<rounds<=registers && iqft<bases.len()==rotations.len()
        &&& out.unwrap().0==sum(bases@,bases@.len())-(if measured {bases[iqft as int] as int} else {0int})
        &&& out.unwrap().1==sum(rotations@,rotations@.len())+(if measured {rounds-1-rotations[iqft as int]} else {0int})
        &&& out.unwrap().2==registers+extra-(if measured {rounds-1} else {0int})
    }),
{
    if bases.len()!=rotations.len() || iqft>=bases.len() || rounds<2 || rounds>registers || extra>u64::MAX-registers {
        return None;
    }
    let b=aggregate(bases)?;
    let r=aggregate(rotations)?;
    let q=registers+extra;
    if !measured {return Some((b,r,q));}
    if b<bases[iqft] || r<rotations[iqft] || r-rotations[iqft]>u64::MAX-(rounds-1) {return None;}
    Some((b-bases[iqft],r-rotations[iqft]+(rounds-1),q-(rounds-1)))
}

// ============================================================================
// Multi-register order-finding Verus proofs
// ============================================================================

// Board codes 0..=5 (0 = PP, 1 = PTP, 2..=5 = order-finding / multi-register schedules).
pub fn board_ok_v2(board:u8, triple:bool, tree:bool, scratch_negation:bool, sliced:bool, shave:bool)
    -> (ok:bool)
    ensures ok <==> (board <= 5 && (triple == (board==1)) && !(board>=2 && scratch_negation)),
{
    let _ = (tree, sliced, shave);
    if board>5 || triple != (board==1) {return false;}
    !(board>=2 && scratch_negation)
}

// Multi-register live width: coherent allocates all `total_rounds` exponent wires;
// measured allocates `control_wires` in `1..=num_regs` and zero IQFT workspace.
pub fn live_width_multi(body:u64, total_rounds:u64, num_regs:u64, control_wires:u64,
                        body_extra:u64, max_iqft_extra:u64, measured:bool)
    -> (out:Option<(u64,u64)>)
    ensures out.is_some() <==> ({
        &&& 0 < num_regs <= total_rounds
        &&& (!measured ==> control_wires == total_rounds)
        &&& (measured ==> 0 < control_wires <= num_regs)
        &&& body + control_wires <= u64::MAX
        &&& body + control_wires + (if measured || body_extra>=max_iqft_extra {body_extra}else{max_iqft_extra}) <= u64::MAX
    }),
    out.is_some() ==> ({
        &&& out.unwrap().0 == body + control_wires
        &&& out.unwrap().1 == if measured || body_extra>=max_iqft_extra {body_extra}else{max_iqft_extra}
    }),
{
    if num_regs==0 || total_rounds<num_regs || control_wires==0 {return None;}
    if !measured && control_wires!=total_rounds {return None;}
    if measured && control_wires>num_regs {return None;}
    if body>u64::MAX-control_wires {return None;}
    let registers=body+control_wires;
    let peak=if measured || body_extra>=max_iqft_extra {body_extra}else{max_iqft_extra};
    if peak>u64::MAX-registers {return None;}
    Some((registers,peak))
}

pub open spec fn sum_u32(xs:Seq<u32>, n:nat) -> int
    recommends n<=xs.len(),
    decreases n,
{
    if n==0 {0} else {sum_u32(xs, (n-1) as nat) + xs[n-1]}
}

pub open spec fn all_pos_u32(xs:Seq<u32>, n:nat) -> bool
    recommends n<=xs.len(),
    decreases n,
{
    if n==0 {true} else {xs[n-1]>0 && all_pos_u32(xs, (n-1) as nat)}
}

proof fn sum_u32_mono(xs:Seq<u32>, a:nat, b:nat)
    requires a<=b<=xs.len(),
    ensures sum_u32(xs, a) <= sum_u32(xs, b),
    decreases b - a,
{
    if a < b {
        sum_u32_mono(xs, a, (b - 1) as nat);
    }
}

proof fn all_pos_u32_false_up(xs:Seq<u32>, a:nat, b:nat)
    requires a<=b<=xs.len(), !all_pos_u32(xs, a),
    ensures !all_pos_u32(xs, b),
    decreases b - a,
{
    if a < b {
        all_pos_u32_false_up(xs, a, (b - 1) as nat);
    }
}

// Multi-register exponent indexing: maps `(reg_id, position)` into `(global_wire_offset, local_bit)`
// with `all_pos_u32(widths)` and `offset < total_rounds <= u32::MAX`.
pub fn multi_power_index(widths:&[u32], reg_id:usize, position:u32, descending:bool, measured:bool)
    -> (out:Option<(u32,u32)>)
    ensures out.is_some() <==> ({
        &&& widths.len()>0 && all_pos_u32(widths@, widths@.len())
        &&& sum_u32(widths@, widths@.len()) <= u32::MAX
        &&& reg_id<widths.len() && position<widths[reg_id as int]
        &&& (!measured || descending)
    }),
    out.is_some() ==> ({
        &&& out.unwrap().1 == if descending {widths[reg_id as int]-1-position} else {position as int}
        &&& out.unwrap().0 == sum_u32(widths@, reg_id as nat) + out.unwrap().1
        &&& out.unwrap().0 < sum_u32(widths@, widths@.len())
    }),
{
    if widths.len()==0 || reg_id>=widths.len() || position>=widths[reg_id] {return None;}
    if measured && !descending {return None;}
    let mut total:u32 = 0;
    let mut prefix:u32 = 0;
    let mut i:usize = 0;
    while i<widths.len()
        invariant
            i<=widths.len(),
            reg_id<widths.len(),
            all_pos_u32(widths@, i as nat),
            total == sum_u32(widths@, i as nat),
            i>reg_id ==> prefix == sum_u32(widths@, reg_id as nat),
        decreases widths.len() - i,
    {
        if widths[i]==0 {
            proof {
                assert(!all_pos_u32(widths@, (i + 1) as nat));
                all_pos_u32_false_up(widths@, (i + 1) as nat, widths@.len());
            }
            return None;
        }
        if total > u32::MAX - widths[i] {
            proof {
                sum_u32_mono(widths@, (i + 1) as nat, widths@.len());
                assert(sum_u32(widths@, (i + 1) as nat) > u32::MAX);
            }
            return None;
        }
        if i == reg_id {
            prefix = total;
        }
        total += widths[i];
        i += 1;
    }
    let local = if descending {widths[reg_id]-1-position} else {position};
    proof {
        sum_u32_mono(widths@, (reg_id + 1) as nat, widths@.len());
        assert(sum_u32(widths@, (reg_id + 1) as nat) == sum_u32(widths@, reg_id as nat) + widths@[reg_id as int]);
    }
    let offset=prefix+local;
    Some((offset, local))
}

// Exact intra-register feedback rotation count over `d` registers: `M - d` when measured, `0` when coherent.
pub open spec fn all_pos_u64(xs:Seq<u64>, n:nat) -> bool
    recommends n<=xs.len(),
    decreases n,
{
    if n==0 {true} else {xs[n-1]>0 && all_pos_u64(xs, (n-1) as nat)}
}

proof fn sum_ge_len(xs:Seq<u64>, n:nat)
    requires n<=xs.len(), all_pos_u64(xs, n),
    ensures sum(xs, n) >= n as int,
    decreases n,
{
    if n>0 {
        sum_ge_len(xs, (n-1) as nat);
    }
}

proof fn sum_u64_mono(xs:Seq<u64>, a:nat, b:nat)
    requires a<=b<=xs.len(),
    ensures sum(xs, a) <= sum(xs, b),
    decreases b - a,
{
    if a < b {
        sum_u64_mono(xs, a, (b - 1) as nat);
    }
}

pub fn feedback_rotations_multi(widths:&[u64], measured:bool) -> (out:Option<(u64,u64)>)
    ensures out.is_some() <==> ({
        &&& widths.len()>0
        &&& all_pos_u64(widths@, widths@.len())
        &&& sum(widths@, widths@.len()) <= u64::MAX
    }),
    out.is_some() ==> ({
        &&& out.unwrap().0 == sum(widths@, widths@.len())
        &&& out.unwrap().1 == if measured {sum(widths@, widths@.len()) - widths@.len()} else {0int}
    }),
{
    if widths.len()==0 {return None;}
    let mut i:usize = 0;
    let mut total:u64 = 0;
    while i<widths.len()
        invariant
            i<=widths.len(),
            all_pos_u64(widths@, i as nat),
            total == sum(widths@, i as nat),
        decreases widths.len() - i,
    {
        if widths[i]==0 {
            proof {
                assert(!all_pos_u64(widths@, (i + 1) as nat));
                all_pos_u64_false_up(widths@, (i + 1) as nat, widths@.len());
            }
            return None;
        }
        if total > u64::MAX - widths[i] {
            proof {
                sum_u64_mono(widths@, (i + 1) as nat, widths@.len());
                assert(sum(widths@, (i + 1) as nat) > u64::MAX);
            }
            return None;
        }
        total += widths[i];
        i += 1;
    }
    proof {
        sum_ge_len(widths@, widths@.len());
    }
    let fb=if measured {total-(widths.len() as u64)} else {0u64};
    Some((total, fb))
}

pub open spec fn count_before(regs:Seq<u32>, k:nat, r:int) -> nat
    recommends k<=regs.len(),
    decreases k,
{
    if k==0 {0} else {count_before(regs, (k-1) as nat, r) + if (regs[k-1] as int)==r {1nat} else {0nat}}
}

proof fn all_pos_u32_elem(xs:Seq<u32>, n:nat, k:int)
    requires n<=xs.len(), all_pos_u32(xs, n), 0<=k<n,
    ensures xs[k] > 0,
    decreases n,
{
    if k < n - 1 {
        all_pos_u32_elem(xs, (n - 1) as nat, k);
    }
}

proof fn all_pos_u64_false_up(xs:Seq<u64>, a:nat, b:nat)
    requires a<=b<=xs.len(), !all_pos_u64(xs, a),
    ensures !all_pos_u64(xs, b),
    decreases b - a,
{
    if a < b {
        all_pos_u64_false_up(xs, a, (b - 1) as nat);
    }
}

// Verify an arbitrary participant-submitted interleaved schedule `(regs[k], bits[k])`
// over `widths`. Proves:
//   - all widths positive, exact length `sum_u32(widths)`
//   - EXACT BIJECTION (injectivity: no duplicate `(reg, bit)` pair; exact count `sum(widths)`)
//   - When `measured == true`: strictly descending intra-register causality
//   - When `measured == false`: accepts ANY valid bijection across all registers & bits
pub fn verify_interleaved_schedule(widths:&[u32], regs:&[u32], bits:&[u32], measured:bool)
    -> (ok:bool)
    ensures ok ==> ({
        &&& widths.len()>0 && all_pos_u32(widths@, widths@.len())
        &&& regs.len()==bits.len() && regs.len() == sum_u32(widths@, widths@.len())
        &&& forall |r:int| 0<=r<widths.len() ==> count_before(regs@, regs@.len(), r) == widths[r]
        &&& forall |k:int| #![trigger regs[k]] #![trigger bits[k]] 0<=k<regs.len() ==> (
            (regs[k] as int) < widths.len()
            && bits[k] < widths[regs[k] as int]
            && (measured ==> bits[k] == widths[regs[k] as int] - 1 - count_before(regs@, k as nat, regs[k] as int))
        )
        &&& forall |a:int, b:int| #![trigger regs[a], regs[b]] #![trigger bits[a], bits[b]]
            0<=a<b<regs.len() ==> (regs[a] != regs[b] || bits[a] != bits[b])
    }),
{
    if widths.len()==0 || regs.len()!=bits.len() {return false;}
    let mut offsets:Vec<usize> = Vec::new();
    let mut total:usize = 0;
    let mut i:usize = 0;
    while i<widths.len()
        invariant
            i<=widths.len(),
            offsets.len()==i,
            all_pos_u32(widths@, i as nat),
            total == sum_u32(widths@, i as nat),
            forall |r:int| 0<=r<i ==> offsets[r] == sum_u32(widths@, r as nat),
        decreases widths.len() - i,
    {
        if widths[i]==0 || (widths[i] as usize) > usize::MAX - total {return false;}
        offsets.push(total);
        total += widths[i] as usize;
        i += 1;
    }
    if regs.len()!=total {return false;}

    let mut seen:Vec<u32> = Vec::new();
    let mut j:usize = 0;
    while j<widths.len()
        invariant
            j<=widths.len(),
            seen.len()==j,
            forall |r:int| 0<=r<j ==> seen[r]==0,
        decreases widths.len() - j,
    {
        seen.push(0u32);
        j += 1;
    }

    let mut used:Vec<bool> = Vec::new();
    let mut u:usize = 0;
    while u<total
        invariant
            u<=total,
            used.len()==u,
            forall |q:int| 0<=q<u ==> !used[q],
        decreases total - u,
    {
        used.push(false);
        u += 1;
    }

    let mut k:usize = 0;
    while k<regs.len()
        invariant
            k<=regs.len()==bits.len()==total,
            seen.len()==widths.len()==offsets.len(),
            used.len()==total,
            all_pos_u32(widths@, widths@.len()),
            total == sum_u32(widths@, widths@.len()),
            forall |r:int| 0<=r<widths.len() ==> offsets[r] == sum_u32(widths@, r as nat),
            forall |r:int| 0<=r<widths.len() ==> seen[r]<=widths[r],
            forall |r:int| 0<=r<widths.len() ==> seen[r]==count_before(regs@, k as nat, r),
            forall |t:int| #![trigger regs[t]] #![trigger bits[t]] 0<=t<k ==> (
                (regs[t] as int) < widths.len()
                && bits[t] < widths[regs[t] as int]
                && (offsets[regs[t] as int] as int) + (bits[t] as int) < total
                && used[(offsets[regs[t] as int] as int) + (bits[t] as int)]
                && (measured ==> bits[t] == widths[regs[t] as int] - 1 - count_before(regs@, t as nat, regs[t] as int))
            ),
            forall |a:int, b:int| #![trigger regs[a], regs[b]] #![trigger bits[a], bits[b]]
                0<=a<b<k ==> (regs[a] != regs[b] || bits[a] != bits[b]),
        decreases regs.len() - k,
    {
        let r_u32 = regs[k];
        if (r_u32 as usize) >= widths.len() {return false;}
        let r = r_u32 as usize;
        let pos = bits[k];
        if seen[r] >= widths[r] || pos >= widths[r] {return false;}
        if measured && pos != widths[r] - 1 - seen[r] {return false;}
        proof {
            sum_u32_mono(widths@, (r + 1) as nat, widths@.len());
            assert(sum_u32(widths@, (r + 1) as nat) == sum_u32(widths@, r as nat) + widths@[r as int]);
        }
        let flat = offsets[r] + (pos as usize);
        if used[flat] {return false;}
        let ghost prev_used = used@;
        let ghost prev_seen = seen@;
        used.set(flat, true);
        seen.set(r, seen[r] + 1);
        proof {
            assert forall |idx:int| 0<=idx<widths.len() implies seen@[idx] == count_before(regs@, (k + 1) as nat, idx) by {
                if idx == r as int {
                    assert(seen@[idx] == prev_seen[idx] + 1);
                    assert(prev_seen[idx] == count_before(regs@, k as nat, idx));
                    assert((regs@[k as int] as int) == idx);
                } else {
                    assert(seen@[idx] == prev_seen[idx]);
                    assert(prev_seen[idx] == count_before(regs@, k as nat, idx));
                    assert((regs@[k as int] as int) != idx);
                }
            };
            assert forall |a:int| 0<=a<k implies (regs@[a] != regs@[k as int] || bits@[a] != bits@[k as int]) by {
                if regs@[a] == regs@[k as int] && bits@[a] == bits@[k as int] {
                    assert(prev_used[flat as int]);
                    assert(false);
                }
            };
            assert forall |t:int| 0<=t<k implies used@[(offsets@[regs@[t] as int] as int) + (bits@[t] as int)] by {
                let idx_t = (offsets@[regs@[t] as int] as int) + (bits@[t] as int);
                assert(prev_used[idx_t]);
                if idx_t == flat as int {
                    assert(used@[idx_t]);
                } else {
                    assert(used@[idx_t] == prev_used[idx_t]);
                }
            };
        }
        k += 1;
    }

    let mut c:usize = 0;
    while c<widths.len()
        invariant
            c<=widths.len()==seen.len(),
            forall |r:int| 0<=r<widths.len() ==> seen[r]==count_before(regs@, regs@.len(), r),
            forall |r:int| 0<=r<c ==> seen[r]==widths[r],
        decreases widths.len() - c,
    {
        if seen[c]!=widths[c] {return false;}
        c += 1;
    }
    true
}

// Multi-register template assembly: the trailing `iqft_count` entries of `bases`/`rotations`
// hold the `d = num_regs` per-register IQFT rows. Measured readout enforces `control_wires <= num_regs`,
// removes all `d` IQFT rows, adds `total_rounds - num_regs` intra-register feedback rotations,
// and reclaims `total_rounds - control_wires` exponent qubits.
pub fn assemble_multi(bases:&[u64], rotations:&[u64], iqft_count:usize,
                      total_rounds:u64, num_regs:u64, control_wires:u64,
                      registers:u64, extra:u64, measured:bool)
    -> (out:Option<(u64,u64,u64)>)
    ensures out.is_some() ==> ({
        &&& bases.len()==rotations.len()
        &&& 0<iqft_count<=bases.len()
        &&& num_regs == iqft_count as u64
        &&& num_regs <= total_rounds <= registers
        &&& (!measured ==> control_wires == total_rounds)
        &&& (measured ==> 0 < control_wires <= num_regs)
        &&& out.unwrap().0 == if measured {
                sum(bases@, (bases.len() - iqft_count) as nat)
            } else {
                sum(bases@, bases@.len())
            }
        &&& out.unwrap().1 == if measured {
                sum(rotations@, (rotations.len() - iqft_count) as nat) + (total_rounds - num_regs)
            } else {
                sum(rotations@, rotations@.len())
            }
        &&& out.unwrap().2 == registers + extra - (if measured {total_rounds - control_wires} else {0int})
    }),
{
    if bases.len()!=rotations.len() || iqft_count==0 || iqft_count>bases.len() {return None;}
    if (iqft_count as u64) != num_regs || total_rounds<num_regs || total_rounds>registers {return None;}
    if control_wires==0 || (!measured && control_wires!=total_rounds) || (measured && control_wires>num_regs) {return None;}
    if extra > u64::MAX - registers {return None;}
    let q = registers + extra;
    if !measured {
        let b = aggregate(bases)?;
        let r = aggregate(rotations)?;
        return Some((b, r, q));
    }
    let body_len = bases.len() - iqft_count;
    let mut b_body:u64 = 0;
    let mut r_body:u64 = 0;
    let mut i:usize = 0;
    while i<body_len
        invariant
            i<=body_len<=bases.len()==rotations.len(),
            b_body == sum(bases@, i as nat),
            r_body == sum(rotations@, i as nat),
        decreases body_len - i,
    {
        if b_body > u64::MAX - bases[i] || r_body > u64::MAX - rotations[i] {return None;}
        b_body += bases[i];
        r_body += rotations[i];
        i += 1;
    }
    let fb = total_rounds - num_regs;
    if r_body > u64::MAX - fb {return None;}
    let saved=total_rounds-control_wires;
    Some((b_body, r_body + fb, q - saved))
}

}
