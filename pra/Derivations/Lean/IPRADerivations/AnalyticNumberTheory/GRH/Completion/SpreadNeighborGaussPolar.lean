import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussBilinear

/-! Polarization of one primitive channel on the simultaneous
trace equations. The actual trace program and residues of its
targets are those of the centered shell. Only the initial value
retains the targets. The first difference is affine, and its
difference in direction u is independent of the evaluation word. -/

set_option autoImplicit false
set_option maxHeartbeats 135000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries

open_ipra
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open SpreadNeighborScalar (residue subst_residue)
open SpreadNeighborSquareShell (trace subst_trace)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def bundle (q d r h i x : PTm n) := pairT (pairT q d) (pairT (pairT r x) (pairT h i))

def traceBody (T : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := fstT (sndT (var 1))
  let c := sndT (sndT (var 1))
  digit (fstT a) (fstT b) (var 0) *
    pairing (trace T (var 0) (sndT b)) (fstT a) (sndT a) (fstT c) (sndT c)

def value (T : PTm 2) (q d f r h i x : PTm n) :=
  ap2 (sumF (traceBody T)) f (bundle q d r h i x)

def constantBody (V : PTm 2) : PTm 2 :=
  let q := fstT (var 1)
  let a := sndT (var 1)
  digit q (fstT a) (var 0) * (pred q * residue (inst2 V (var 0) (sndT a)) q)

def cost (V : PTm 2) (q f r x : PTm n) :=
  ap2 (sumF (constantBody V)) f (pairT q (pairT r x))

def phase (T V : PTm 2) (q d f r i x : PTm n) :=
  value T q d f r i i x + cost V q f r x

def polar (T : PTm 2) (q d f r h i x : PTm n) :=
  value T q d f r h i x + value T q d f r i h x

def delta (T : PTm 2) (q d f r h i x : PTm n) :=
  value T q d f r h h x + polar T q d f r h i x

ipra_subst bundle
ipra_subst value [subst_bundle]
ipra_subst cost
ipra_subst phase [subst_value,subst_cost]
ipra_subst polar [subst_value]
ipra_subst delta [subst_value,subst_polar]

theorem trace_at (T : PTm 2) (q d r h i x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (traceBody T) j (bundle q d r h i x) ≐
      digit q r j * pairing (trace T j x) q d h i := by
  ipra_eval [traceBody,bundle,subst_digit,subst_pairing,subst_trace]

theorem constant_at (V : PTm 2) (q r x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (constantBody V) j (pairT q (pairT r x)) ≐
      digit q r j * (pred q*residue (inst2 V j x) q) := by
  change Γ ⊢[PRAAx] Syn.subst ![j,pairT q (pairT r x)] (constantBody V) ≐ _
  simp only [constantBody,PTm.subst_mul,subst_digit,subst_inst2,subst_residue,PTm.subst_pred,
    subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw* [fst_pair,snd_pair] using [subst_digit,subst_residue]

theorem right (T : PTm 2) (q d f r u h i x : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] rem (value T q d f r u (vector q d one h i) x) q ≐
      rem (value T q d f r u h x+value T q d f r u i x) q := by
  refine split_sum (traceBody T) _ _ _ _ _ hq ?_
  ipra_enter [_hj] with [hq] using [subst_bundle,subst_vector]
  refine (congrAp2 remF (trace_at T _ _ _ _ _ _ _) (.eqRefl _)).eqTrans
    (Prf.eqTrans ?_ (congrAp2 remF (congrAdd (trace_at T _ _ _ _ _ _ _)
      (trace_at T _ _ _ _ _ _ _)) (.eqRefl _)).eqSymm)
  exact multiply _ _ _ _ _ hq (add_right _ _ _ _ _ _ hq)

theorem left (T : PTm 2) (q d f r u h i x : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] rem (value T q d f r (vector q d one h i) u x) q ≐
      rem (value T q d f r h u x+value T q d f r i u x) q := by
  refine split_sum (traceBody T) _ _ _ _ _ hq ?_
  ipra_enter [_hj] with [hq] using [subst_bundle,subst_vector]
  refine (congrAp2 remF (trace_at T _ _ _ _ _ _ _) (.eqRefl _)).eqTrans
    (Prf.eqTrans ?_ (congrAp2 remF (congrAdd (trace_at T _ _ _ _ _ _ _)
      (trace_at T _ _ _ _ _ _ _)) (.eqRefl _)).eqSymm)
  exact multiply _ _ _ _ _ hq (add_left _ _ _ _ _ _ hq)

theorem first_difference (T V : PTm 2) (q d f r h i x : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] rem (phase T V q d f r (vector q d one h i) x) q ≐
      rem (phase T V q d f r i x+delta T q d f r h i x) q := by
  have p := Common.pos_of_two_le hq
  have a := (left T q d f r (vector q d one h i) h i x hq).eqTrans (rem_add_congr p
    (right T q d f r h h i x hq) (right T q d f r i h i x hq))
  unfold phase delta polar
  exact (rem_add_congr p a (.eqRefl _)).eqTrans (congrAp2 remF (by ipra_ring) (.eqRefl _))

theorem second_difference (T : PTm 2) (q d f r h i u x : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] rem (delta T q d f r h (vector q d one i u) x) q ≐
      rem (delta T q d f r h i x+polar T q d f r h u x) q := by
  have p := Common.pos_of_two_le hq
  have a := rem_add_congr p (right T q d f r h i u x hq) (left T q d f r h i u x hq)
  unfold delta polar
  exact (rem_add_congr p (.eqRefl _) a).eqTrans (congrAp2 remF (by ipra_ring) (.eqRefl _))

#print axioms first_difference
#print axioms second_difference

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries
