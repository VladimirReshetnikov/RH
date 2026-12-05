import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterRightStripTail
import IPRADerivations.Analysis.Exponential.FiniteSeries.Products.GaussianScalarExponentialProductTail

/-! The original finite Dirichlet rows on one dyadic block at rational
real part strictly greater than one. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterFractionalBlock

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono bounded_radius_mono_den)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalHorner (positive_product)
open GeneratedExponentTables (count subst_count)
open GaussianScalarExponentialProductTail (sum_bound termsBounded)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFiniteProduct (offset_at)
open CorrectedCharacterWeightedTail (body)
open ChangedLevelPrimePrefix (source_row prefixData subst_prefixData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A finite window of length at most C times its left endpoint. -/
theorem scaled_block_bound (q ordinal c K p a b u v den M L r C : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a) (hd : Γ ⊢[PRAAx] le one den)
    (hM : Γ ⊢[PRAAx] le (unit (r*b)) M) (hL : Γ ⊢[PRAAx] le L (C*M)) :
    let x := prefixData q ordinal c K p a b u v den
    Γ ⊢[PRAAx] bounded (sum (offB body) L (pairT M x)) (num 17*C) (num 16*unit r) := by
  let x := prefixData q ordinal c K p a b u v den
  let B := num 16*(M*unit r)
  have hp16 : Γ ⊢[PRAAx] le one (num 16) := Common.one_le_succ (num 15)
  have hcore := le_trans (unit_positive (r*b)) hM
  have hB := positive_product _ _ hp16 (positive_product _ _ hcore (unit_positive r))
  have rows : Γ ⊢[PRAAx] termsBounded (offB body) L (pairT M x) (num 17) B := by
    refine .allI (.impI ?_)
    simp only [x,B,Syn.shift,subst_pairT,subst_prefixData,subst_unit,PTm.subst_mul,PTm.subst_num]
    let sh (t : PTm n) := Syn.shift t
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh L) :: Γ.map Fm.shift
    let N := succ (sh M+i)
    let y := prefixData (sh q) (sh ordinal) (sh c) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den)
    have hq' : Δ ⊢[PRAAx] sh q ≐ succ (pred (sh q)) := Common.pos_of_one_le (Order.shift_one_le hq).wk
    have ho' : Δ ⊢[PRAAx] lt (sh ordinal) (count (sh q)) := by
      simpa only [sh,Syn.shift,subst_count] using (Order.shift_lt ho).wk
    have hc' : Δ ⊢[PRAAx] le (num 552) (sh c) := by
      simpa only [sh,Syn.shift,PTm.subst_num] using (Order.shift_le hc).wk
    have hp' : Δ ⊢[PRAAx] le (num 7) (sh p) := by
      simpa only [sh,Syn.shift,PTm.subst_num] using (Order.shift_le hp).wk
    have hM' : Δ ⊢[PRAAx] le (unit (sh r*sh b)) (sh M) := by
      simpa only [sh,Syn.shift,subst_unit,PTm.subst_mul] using (Order.shift_le hM).wk
    have lower : Δ ⊢[PRAAx] le (sh M) N := le_trans (le_add_right _ _) (le_succ_self _)
    have hN := le_trans hM' lower
    have actual := RawCharacterRightStripTail.fraction_factor_bound (sh q) (sh ordinal) (sh c) (sh K) (sh p) N
      (sh a) (sh b) (sh u) (sh v) (sh den) (sh r) hq' ho' hc' hp' (Order.shift_one_le hb).wk
      (Order.shift_lt ha).wk hN (Order.shift_one_le hd).wk
    have common := bounded_radius_mono_den
      (positive_product _ _ (Common.one_le_succ (num 15)) (positive_product _ _ (le_trans (unit_positive _) hM') (unit_positive _)))
      (mul_le_mul_left (num 16) (mul_le_mul_right (unit (sh r)) lower)) actual
    have e := (offset_at (Γ := Δ) body (sh M) i y).eqTrans
      (source_row (sh q) (sh ordinal) (sh c) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den) (sh M+i) hq')
    exact bound_congr e.eqSymm (.eqRefl _) (.eqRefl _) common
  have total := sum_bound (offB body) L (pairT M x) (num 17) B hB rows
  exact bounded_radius_mono _ _ _ _ _ hB (positive_product _ _ hp16 (unit_positive _))
    (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (num 17*(num 16*unit r)) hL)) total

/-- The actual rows M+1 through M+L, with L≤M, cost at most
17/(16*2^r) once the dyadic starting scale reaches 2^(r*b). -/
theorem block_bound (q ordinal c K p a b u v den M L r : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a) (hd : Γ ⊢[PRAAx] le one den)
    (hM : Γ ⊢[PRAAx] le (unit (r*b)) M) (hL : Γ ⊢[PRAAx] le L M) :
    let x := prefixData q ordinal c K p a b u v den
    Γ ⊢[PRAAx] bounded (sum (offB body) L (pairT M x)) (num 17) (num 16*unit r) := by
  have paid := scaled_block_bound q ordinal c K p a b u v den M L r one hq ho hc hp hb ha hd hM
    (le_congr (.eqRefl L) (one_mul M).eqSymm hL)
  exact bound_congr (.eqRefl _) (Common.mul_one_right (num 17)) (.eqRefl _) paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterFractionalBlock
