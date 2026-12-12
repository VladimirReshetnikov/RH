import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussSaved

/-! Each row is tested only against the d coordinate columns.
The matrix congruence I = Polar(V) + SR then recovers any digit
from its probe and the retained coordinates, even over composite q. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def unpack : PTm 2 := digit (fstT (var 1)) (sndT (var 1)) (var 0)

theorem unpack_at (q h j : PTm n) :
    Γ ⊢[PRAAx] inst2 unpack j (pairT q h) ≐ digit q h j := by
  ipra_eval [unpack,subst_digit]

namespace Program

def cell (P : Program) (A : System) (r i j x : PTm n) :=
  field A.T (inst1 A.q x) (inst1 A.d x) (inst1 A.f x) (inst1 A.r x)
    (inst2 P.V i x) (inst1 A.z x) j + P.matrix r i j x

def equation (P : Program) (A : System) (r i x : PTm n) :=
  Fm.all (lt (var 0) (inst1 A.d (Syn.shift x)) ⟶
    (rem (P.cell A (Syn.shift r) (Syn.shift i) (var 0) (Syn.shift x)) (inst1 A.q (Syn.shift x)) ≐
      rem (eqb (Syn.shift i) (var 0)) (inst1 A.q (Syn.shift x))))

def factors (P : Program) (A : System) (r x : PTm n) :=
  Fm.all (lt (var 0) (inst1 A.d (Syn.shift x)) ⟶
    lt (inst2 P.V (var 0) (Syn.shift x)) (A.size (Syn.shift x)) ⋏
    P.equation A (Syn.shift r) (var 0) (Syn.shift x))

ipra_subst cell [subst_field,subst_matrix]
ipra_subst equation [subst_cell,Syn.subst_shift,Syn.shift_subst]
ipra_subst factors [System.subst_size,subst_equation,Syn.subst_shift,Syn.shift_subst]

theorem contract (P : Program) (A : System) (r i h x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x)) (hi : Γ ⊢[PRAAx] lt i (inst1 A.d x))
    (e : Γ ⊢[PRAAx] P.equation A r i x) :
    let q := inst1 A.q x
    let d := inst1 A.d x
    let v := inst2 P.V i x
    Γ ⊢[PRAAx] digit q h i ≐ rem (polar A.T q d (inst1 A.f x) (inst1 A.r x)
      h v (inst1 A.z x) + P.restore q d r h i x) q := by
  intro q d v
  have p := Common.pos_of_two_le hq
  have u := (sum_delta (Γ := Γ) (x := pairT q h) unpack hi).eqTrans (unpack_at _ _ _)
  refine (Euler.rem_small hq (show Γ ⊢[PRAAx] lt (digit q h i) q from
    (div_mod_at p).andE₂)).eqSymm.eqTrans ((congrAp2 remF u.eqSymm (.eqRefl _)).eqTrans ?_)
  refine Prf.eqTrans ?_ (congrAp2 remF (congrAdd (contraction _ _ _ _ _ _ _ _)
    (fubini P.expansion r d (frame q h i x)).eqSymm) (.eqRefl _))
  apply rem_sum_add _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)
  dsimp only [q,d,v]
  ipra_enter [hj] with [hq] using [subst_inst1,subst_frame,subst_bundle]
  rw [inst2_dB]
  ipra_rw [fst_pair,snd_pair,unpack_at,probe_at,ambient_at]
    using [subst_digit,subst_field,subst_matrix]
  have a := e.allOpen.wk.impE hj
  refine (rem_mul_congr (Common.pos_of_two_le hq) a.eqSymm (.eqRefl _)).eqTrans
    (congrAp2 remF ?_ (.eqRefl _))
  unfold cell Syn.shift
  ipra_ring

end Program

#print axioms Program.contract

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank
