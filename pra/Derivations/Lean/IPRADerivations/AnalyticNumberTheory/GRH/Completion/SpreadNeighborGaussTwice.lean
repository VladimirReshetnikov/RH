import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussTwoDensity

/-! A doubled dual response is enough to recover twice the
missing digits of a stationary word. Compare the polar sum for h
plus the doubled i-th digit of k with the sum after swapping h and k.
The terms outside the initial block agree by the retained digits. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Doubled

def entry (A : System) (V : PTm 2) (i j x : PTm n) :=
  (terminalList A V).effect A i j x

def row (A : System) (V : PTm 2) (m i x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    rem (entry A V (Syn.shift i) (var 0) (Syn.shift x)) (inst1 A.q (Syn.shift x)) ≐
      rem (two*eqb (Syn.shift i) (var 0)) (inst1 A.q (Syn.shift x)))

def block (A : System) (V : PTm 2) (m x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    lt (inst2 V (var 0) (Syn.shift x)) (A.size (Syn.shift x)) ⋏
      row A V (Syn.shift m) (var 0) (Syn.shift x))

def agree (q d m h k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶ le (Syn.shift m) (var 0) ⟶
    digit (Syn.shift q) (Syn.shift h) (var 0) ≐ digit (Syn.shift q) (Syn.shift k) (var 0))

ipra_subst entry [Complement.subst_effect]
ipra_subst row [subst_entry,Syn.subst_shift,Syn.shift_subst]
ipra_subst block [System.subst_size,subst_row,Syn.subst_shift,Syn.shift_subst]
ipra_subst agree [subst_digit,Syn.subst_shift,Syn.shift_subst]

def twice : PTm 2 := two*unpack

def mix (T : PTm 2) : PTm 2 :=
  inst2 (pB (weighted T)) (var 0) (fstT (var 1)) + inst2 (dB twice) (var 0) (sndT (var 1))

def data (q d f b i v h k x : PTm n) :=
  pairT (pairT f (bundle q d b h v x)) (pairT i (pairT q k))

ipra_subst data [subst_bundle]

theorem twice_at (q h i : PTm n) :
    Γ ⊢[PRAAx] inst2 twice i (pairT q h) ≐ two*digit q h i := by
  simp only [twice,inst2,two,one,PTm.subst_mul,PTm.subst_zero,PTm.subst_succ]
  exact congrMul (.eqRefl _) (unpack_at _ _ _)

theorem mix_at (T : PTm 2) (i u v : PTm n) :
    Γ ⊢[PRAAx] inst2 (mix T) i (pairT u v) ≐
      inst2 (pB (weighted T)) i u + inst2 (dB twice) i v := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT u v] (mix T) ≐ _
  simp only [mix,PTm.subst_add,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrAdd (congrInst2 _ (.eqRefl _) (fst_pair _ _)) (congrInst2 _ (.eqRefl _) (snd_pair _ _))

theorem term (T : PTm 2) (q d f b i v h k x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (mix T) j (data q d f b i v h k x) ≐
      digit q h j*field T q d f b v x j + eqb i j*(two*digit q k j) := by
  unfold data
  refine (mix_at _ _ _ _).eqTrans (congrAdd (probe_at _ _ _ _ _ _ _ _ _) ?_)
  rw [inst2_dB]
  ipra_rw [fst_pair,snd_pair,twice_at]

theorem mixed (A : System) (i v h k x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (inst1 A.d x)) :
    let q := inst1 A.q x
    let d := inst1 A.d x
    let f := inst1 A.f x
    let b := inst1 A.r x
    let z := inst1 A.z x
    Γ ⊢[PRAAx] ap2 (sumF (mix A.T)) d (data q d f b i v h k z) ≐
      polar A.T q d f b h v z + two*digit q k i := by
  intro q d f b z
  refine Prf.eqTrans ?_ (congrAdd (contraction _ _ _ _ _ _ _ _)
    ((sum_delta (x := pairT q k) twice hi).eqTrans (twice_at q k i)))
  apply sum_parts
  unfold data
  ipra_enter [_hj] using [subst_bundle]
  exact mix_at _ _ _ _


end Doubled

#print axioms Doubled.mixed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank
