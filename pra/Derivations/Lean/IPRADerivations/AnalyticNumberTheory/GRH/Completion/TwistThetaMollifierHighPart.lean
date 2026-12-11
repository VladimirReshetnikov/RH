import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightMollifierCut
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightGaussianBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPanelVariation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightDirichletPrefix
import IPRADerivations.Analysis.Series.ReciprocalSquares.GaussianReciprocalSquareInterval
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerDifference
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.RewriteTactics

/-! Bound the original mollifier suffix above time one on the finite
right-edge grid. A unit modifier is allowed at every time address. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaMollifierHighPart

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalFiniteSum (sum subst_sum sum_index_congr sum_singleton)
open GaussianRationalHorner (canonical canonical_congr qmul_canonical positive_product)
open GaussianRationalMatrixFiniteSums (sum_split)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bounded_product bounded_product_one_right bound_congr)
open GaussianReciprocalSquareInterval
  (scaledRowsBoundedOn subst_scaledRowsBoundedOn scaled_row_bound_on_at scaled_tail_bound_on)
open TwistThetaAmplitudes (unitAmplitudes subst_unitAmplitudes amplitude_at)
open TwistThetaCandidateReadback (primeCharacter primeThetaBody)
open TwistThetaGaussianParityVariation (sample)
open TwistThetaOriginalCoefficients (originalBody originalData subst_originalData)
open TwistThetaOriginalTruncation (thetaSum character_unit)
open TwistThetaPanelVariation (prime_sample_at)
open TwistThetaRightGaussianBounds (sample_bounds)
open TwistThetaRightMollifierCut (mollifierGrid)
open TwistThetaRightOriginGrid (cell gridBody gridData subst_gridData cell_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem prefix_square_bound (t : PTm 2) (N A D x : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D)
    (h₀ : Γ ⊢[PRAAx] canonical (inst2 t zero x))
    (rows : Γ ⊢[PRAAx] scaledRowsBoundedOn t zero N A D x) :
    Γ ⊢[PRAAx] bounded (sum t N x) (A+A) D := by
  let M := monus N one
  let y := pairT one x
  have split : Γ ⊢[PRAAx] N ≐ one+M := eq_add_of_le hN
  have first := scaled_row_bound_on_at t zero N A D x zero rows hN
  have head : Γ ⊢[PRAAx] bounded (sum t one x) A D :=
    bound_congr (GaussianRationalFiniteSum.sum_singleton t x (.eqRefl _) h₀).eqSymm (.eqRefl _) (by ipra_ring) first
  have tailRows : Γ ⊢[PRAAx] scaledRowsBoundedOn (offB t) one M A D y := by
    unfold scaledRowsBoundedOn
    ipra_enter [hi] with [split, rows] using [M, y, subst_scaledRowsBoundedOn]
    ipra_scope i sh Δ shifting [N, A, D, x]
    have inside : Δ ⊢[PRAAx] lt (one+i) N' :=
      le_congr (add_succ one i) split.eqSymm (add_le_add_left one hi)
    have cap := scaled_row_bound_on_at t zero N' A' D' x' (one+i) rows inside
    have read := inst2_offB_pair (Γ := Δ) t i one x'
    have den : Δ ⊢[PRAAx] D'*(succ (zero+(one+i))*succ (zero+(one+i))) ≐
        D'*(succ (one+i)*succ (one+i)) :=
      congrMul (.eqRefl D') (congrMul (congrSucc (zero_add _)) (congrSucc (zero_add _)))
    exact bound_congr read.eqSymm (.eqRefl _) den cap
  have tail := scaled_tail_bound_on (offB t) one M A D y (le_refl _) hD tailRows
  have tail' := bound_congr (.eqRefl _) (.eqRefl _) (Common.mul_one_right D) tail
  have read := (sum_index_congr t split (.eqRefl x)).eqTrans (GaussianRationalMatrixFiniteSums.sum_split t one M x)
  exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) (GaussianRationalPowerDifference.bounded_sum_same _ _ _ _ _ hD head tail')

private theorem coefficient_bound (f : PTm 2) (k d U V j p x z C : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (hj : Γ ⊢[PRAAx] le j one) (amp : Γ ⊢[PRAAx] bounded (inst2 f k x) C one) :
    Γ ⊢[PRAAx] bounded
      (inst2 (primeThetaBody (originalBody f)) k (pairT d (originalData U V j p x z)))
      (C*pw V (num 3)) (pw U (num 3)*(succ k*succ k)) := by
  let n := succ k
  let E := pw U (num 3)
  let D := pw (n*U) (num 3)
  have hn := Common.one_le_succ (Γ := Γ) k
  have hD : Γ ⊢[PRAAx] le one D := pw_one_le (positive_product n U hn hU) _
  have hE : Γ ⊢[PRAAx] le one E := pw_one_le hU _
  have theta := (sample_bounds (n*U) V j z p (positive_product n U hn hU) hV hj).andE₂
  have coef := bounded_product_one_right (le_refl one) amp (character_unit d n)
  have product := bounded_product _ _ C one (pw V (num 3)) D (le_refl one) hD
    (bound_congr (GaussianRationalPowerAlgebra.qmul_commutative _ _) (Common.mul_one_right C) (.eqRefl _) coef) theta
  have den : Γ ⊢[PRAAx] le (E*(n*n)) D := by
    have cubed : Γ ⊢[PRAAx] le (n*n) (pw n (num 3)) := by
      have room := mul_le_mul_left (n*n) hn
      exact le_congr (Common.mul_one_right _) (by unfold n; ipra_pow_eq) room
    exact le_congr (.eqRefl _) (by unfold D E n; ipra_pow_eq) (mul_le_mul_left E cubed)
  have pos : Γ ⊢[PRAAx] le one (E*(n*n)) := by ipra_pos with [hn, hE]
  have cap := bounded_radius_mono _ _ _ _ _ hD pos (mul_le_mul_left (C*pw V (num 3)) den)
    (bound_congr (.eqRefl _) (.eqRefl _) (one_mul D) product)
  exact bound_congr (prime_sample_at f k d U V j p x z).eqSymm (.eqRefl _) (.eqRefl _) cap

private theorem theta_high_bound (f : PTm 2) (N d U V j p x z C : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (hj : Γ ⊢[PRAAx] le j one) (amp : Γ ⊢[PRAAx] TwistThetaRightDirichletPrefix.amplitudeCap f N x C) :
    Γ ⊢[PRAAx] bounded (thetaSum f N d U V j p x z)
      (C*pw V (num 3)+C*pw V (num 3)) (pw U (num 3)) := by
  let t := primeThetaBody (originalBody f)
  let y := pairT d (originalData U V j p x z)
  have zeroCanonical : Γ ⊢[PRAAx] canonical (inst2 t zero y) :=
    canonical_congr (prime_sample_at f zero d U V j p x z) (qmul_canonical _ _)
  apply prefix_square_bound t N (C*pw V (num 3)) (pw U (num 3)) y hN (pw_one_le hU _) zeroCanonical
  unfold scaledRowsBoundedOn
  unfold TwistThetaRightDirichletPrefix.amplitudeCap at amp
  ipra_enter [hi] with [hU, hV, hj] using [y, subst_originalData, PTm.subst_num, subst_ap2]
  ipra_scope i sh Δ shifting [N, d, U, V, j, p, x, z, C]
  have bound := coefficient_bound f i d' U' V' j' p' x' z' C' hU hV hj (amp.allOpen.wk.impE hi)
  have den : Δ ⊢[PRAAx] pw U' (num 3)*(succ i*succ i) ≐
      pw U' (num 3)*(succ (zero+i)*succ (zero+i)) :=
    congrMul (.eqRefl _) (congrMul (congrSucc (zero_add i)).eqSymm (congrSucc (zero_add i)).eqSymm)
  exact bound_congr (.eqRefl _) (.eqRefl _) den bound

/-- The original suffix above time one needs unit phase observations only
at the addresses of that suffix. -/
theorem mollifier_high_bound_on (f phase : PTm 2) (L N d V j p x z y C : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hV : Γ ⊢[PRAAx] le one V) (hj : Γ ⊢[PRAAx] le j one)
    (amp : Γ ⊢[PRAAx] TwistThetaRightDirichletPrefix.amplitudeCap f N x C)
    (phases : Γ ⊢[PRAAx] unitAmplitudes (offB phase) L (pairT V y)) :
    Γ ⊢[PRAAx] bounded (mollifierGrid f phase V L N d V j p x z y) (C+C) one := by
  let body := gridBody f phase
  let data := gridData N d V j p x z y
  let s := (C+C)*V
  have rows : Γ ⊢[PRAAx] scaledRowsBoundedOn (offB body) V L s one (pairT V data) := by
    unfold scaledRowsBoundedOn
    ipra_enter [hi] with [hN, hV, hj, amp, phases]
      using [s, data, subst_gridData, TwistThetaRightDirichletPrefix.subst_amplitudeCap, subst_unitAmplitudes]
    ipra_scope i sh Δ shifting [L, N, d, V, j, p, x, z, y, C]
    let k := V'+i
    let U := succ k
    let D := pw U (num 3)
    let A := C'*pw V' (num 3)
    have hU : Δ ⊢[PRAAx] le one U := Common.one_le_succ k
    have hD : Δ ⊢[PRAAx] le one D := pw_one_le hU _
    have unit : Δ ⊢[PRAAx] bounded (inst2 phase k y') one one :=
      bound_congr (inst2_offB_pair phase i V' y') (.eqRefl _) (.eqRefl _)
        (amplitude_at (offB phase) L' (pairT V' y') i phases hi)
    have theta := theta_high_bound f N' d' U V' j' p' x' z' C' hN hU hV hj amp
    have time := bounded_product _ _ (A+A) D U V' hD hV theta (radius_bounded U V' hV)
    have hDV : Δ ⊢[PRAAx] le one (D*V') := positive_product _ _ hD hV
    have twisted := bound_congr (.eqRefl _) (Common.mul_one_right _) (.eqRefl _)
      (bounded_product_one_right hDV time unit)
    have total := bounded_product _ _ one V' ((A+A)*U) (D*V') hV hDV (radius_bounded one V' hV) twisted
    have check : Δ ⊢[PRAAx] (one*((A+A)*U))*(one*(U*U)) ≐
        ((C'+C')*V')*(V'*(D*V')) := by
      dsimp only [A,D]
      have cubeU : Δ ⊢[PRAAx] pw U (num 3) ≐ (U*U)*U :=
        (pw_succ U two).eqTrans (congrMul (Common.pw_two U) (.eqRefl U))
      have cubeV : Δ ⊢[PRAAx] pw V' (num 3) ≐ (V'*V')*V' :=
        (pw_succ V' two).eqTrans (congrMul (Common.pw_two V') (.eqRefl V'))
      ipra_rw [cubeV,cubeU]
      ipra_ring
    have pos : Δ ⊢[PRAAx] le one (one*(U*U)) := by ipra_pos with [hU]
    have cap := bounded_radius_mono _ _ _ _ _ (positive_product _ _ hV hDV) pos
      (le_congr (.eqRefl _) check (le_refl _)) total
    have read := (inst2_offB_pair (Γ := Δ) body i V' (gridData N' d' V' j' p' x' z' y')).eqTrans
      (cell_at f phase k N' d' V' j' p' x' z' y')
    exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) cap
  have high := scaled_tail_bound_on (offB body) V L s one (pairT V data) hV (le_refl one) rows
  have pay : Γ ⊢[PRAAx] le (s*one) ((C+C)*(one*V)) :=
    le_congr (Common.mul_one_right s).eqSymm (congrMul (.eqRefl _) (one_mul V).eqSymm) (le_refl s)
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ (le_refl one) hV) (le_refl one) pay high

/-- The original suffix of the right-edge grid above one is bounded
by twice the coefficient amplitude cap, at every finite upper endpoint. -/
theorem mollifier_high_bound (f phase : PTm 2) (L N d V j p x z y C : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hV : Γ ⊢[PRAAx] le one V) (hj : Γ ⊢[PRAAx] le j one)
    (amp : Γ ⊢[PRAAx] TwistThetaRightDirichletPrefix.amplitudeCap f N x C)
    (phases : Γ ⊢[PRAAx] unitAmplitudes phase (V+L) y) :
    Γ ⊢[PRAAx] bounded (mollifierGrid f phase V L N d V j p x z y) (C+C) one := by
  apply mollifier_high_bound_on f phase L N d V j p x z y C hN hV hj amp
  unfold unitAmplitudes
  ipra_enter [hi] with [phases] using [subst_unitAmplitudes, subst_inst2]
  ipra_scope i sh Δ shifting [V,L,y]
  have inside : Δ ⊢[PRAAx] lt (V'+i) (V'+L') :=
    le_congr (add_succ V' i) (.eqRefl _) (add_le_add_left V' hi)
  exact bound_congr (inst2_offB_pair phase i V' y').eqSymm (.eqRefl _) (.eqRefl _)
    (amplitude_at phase (V'+L') y' (V'+i) phases inside)

#print axioms mollifier_high_bound_on
#print axioms mollifier_high_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaMollifierHighPart
