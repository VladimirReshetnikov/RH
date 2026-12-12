import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterRightStripTail
import IPRADerivations.Analysis.Exponential.FiniteSeries.Products.GaussianScalarExponentialProductTail
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics

/-! The original finite Dirichlet rows on one dyadic block at rational
real part strictly greater than one. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterFractionalBlock

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit subst_unit bounded_radius_mono bounded_radius_mono_den)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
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
  have hcore : Γ ⊢[PRAAx] le one M := le_trans (b := unit (r*b)) (by ipra_pos) hM
  have hB : Γ ⊢[PRAAx] le one B := by ipra_pos
  have rows : Γ ⊢[PRAAx] termsBounded (offB body) L (pairT M x) (num 17) B := by
    refine .allI (.impI ?_)
    simp only [x,B,Syn.shift,subst_pairT,subst_prefixData,subst_unit,PTm.subst_mul,PTm.subst_num]
    let sh (t : PTm n) := Syn.shift t
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh L) :: Γ.map Fm.shift
    let N := succ (sh M+i)
    let y := prefixData (sh q) (sh ordinal) (sh c) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den)
    ipra_wk [hq, ho, hc, hp, hb, ha, hd, hM, hcore] using
      [sh, Syn.shift, subst_count, PTm.subst_num, subst_unit, PTm.subst_mul]
    have hq' : Δ ⊢[PRAAx] sh q ≐ succ (pred (sh q)) := Common.pos_of_one_le hq
    have lower : Δ ⊢[PRAAx] le (sh M) N := le_trans (le_add_right _ _) (le_succ_self _)
    have actual := RawCharacterRightStripTail.fraction_factor_bound (sh q) (sh ordinal) (sh c) (sh K) (sh p) N
      (sh a) (sh b) (sh u) (sh v) (sh den) (sh r) hq' ho hc hp hb ha (le_trans hM lower) hd
    have common := bounded_radius_mono_den
      (by
        dsimp only [sh, Syn.shift]
        ipra_pos with [hcore] : Δ ⊢[PRAAx] le one (num 16*(sh M*unit (sh r))))
      (mul_le_mul_left (num 16) (mul_le_mul_right (unit (sh r)) lower)) actual
    have e := (offset_at (Γ := Δ) body (sh M) i y).eqTrans
      (source_row (sh q) (sh ordinal) (sh c) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den) (sh M+i) hq')
    exact bound_congr e.eqSymm (.eqRefl _) (.eqRefl _) common
  have total := sum_bound (offB body) L (pairT M x) (num 17) B hB rows
  exact bounded_radius_mono _ _ _ _ (num 16*unit r) hB (by ipra_pos)
    (le_congr (by ipra_ring) (by
      dsimp only [B]
      ipra_ring) (mul_le_mul_right (num 17*(num 16*unit r)) hL)) total

/-- The actual rows M+1 through M+L, with L≤M, cost at most
17/(16*2^r) once the dyadic starting scale reaches 2^(r*b). -/
theorem block_bound (q ordinal c K p a b u v den M L r : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a) (hd : Γ ⊢[PRAAx] le one den)
    (hM : Γ ⊢[PRAAx] le (unit (r*b)) M) (hL : Γ ⊢[PRAAx] le L M) :
    let x := prefixData q ordinal c K p a b u v den
    Γ ⊢[PRAAx] bounded (sum (offB body) L (pairT M x)) (num 17) (num 16*unit r) := by
  have paid := scaled_block_bound q ordinal c K p a b u v den M L r one hq ho hc hp hb ha hd hM (by ipra_le! with [hL])
  exact bound_congr (.eqRefl _) (Common.mul_one_right (num 17)) (.eqRefl _) paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterFractionalBlock
