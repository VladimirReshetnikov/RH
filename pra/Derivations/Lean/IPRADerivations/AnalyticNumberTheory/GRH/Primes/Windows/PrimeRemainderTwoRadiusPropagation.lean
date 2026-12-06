import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderTwoRadiusSum
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderLaplaceCauchyDiskCaps
import IPRADerivations.Analysis.Polynomials.Elimination.Bivariate.Gaussian.GaussianBivariatePowerExpansion

/-! Explicit two-radius propagation on an arbitrary finite original
polynomial. The paid accuracy is independent of its degree. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderTwoRadiusPropagation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianBalancedRadiusSyntax (coefficient subst_coefficient)
open GaussianBivariatePowerExpansion (evaluate_power_sum)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalFiniteSum (sum sum_index_congr subst_sum)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalPowerDifference (bounded_sum_same bounded_power_integer)
open GaussianRationalPowerExpansion (termBody term_body_at)
open GaussianRationalReciprocal (power bound_congr bounded_product_one_right)
open GaussianRootSchedule (binaryLength binary_length_correct subst_binaryLength)
open PrimeRemainderCauchyScaledCircle (evaluatedCircle coefficient_bound subst_evaluatedCircle)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderTwoRadiusSum (growingRows growing_sum decayingRows decaying_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def splitDegree (M k : PTm n) : PTm n := k+binaryLength M+two
def inputPrecision (M k : PTm n) : PTm n := splitDegree M k+succ k
ipra_subst splitDegree
ipra_subst inputPrecision

theorem head_payment (M k : PTm n) : Γ ⊢[PRAAx]
    unit (splitDegree M k)*unit (succ k) ≐ unit (inputPrecision M k) :=
  (pw_add two (splitDegree M k) (succ k)).eqSymm

theorem tail_payment (M k : PTm n) : Γ ⊢[PRAAx] le (two*M*unit (succ k)) (unit (splitDegree M k)) := by
  let L := binaryLength M
  have split : Γ ⊢[PRAAx] splitDegree M k ≐ L+(succ k+one) := by unfold splitDegree; dsimp only [L]; ipra_ring
  have target : Γ ⊢[PRAAx] unit (splitDegree M k) ≐ two*unit L*unit (succ k) :=
    (congrAp2 powF split (.eqRefl _)).eqTrans ((pw_add two L (succ k+one)).eqTrans
      ((congrMul (.eqRefl _) ((pw_add two (succ k) one).eqTrans (congrMul (.eqRefl _) (pw_one two)))).eqTrans (by unfold unit; ipra_ring)))
  have raw := mul_le_mul_left two (mul_le_mul_right (unit (succ k)) (binary_length_correct (Γ := Γ) M).andE₁)
  exact le_congr (mul_assoc _ _ _).eqSymm ((mul_assoc _ _ _).eqSymm.eqTrans target.eqSymm) raw

def coefficientCaps (C d M p : PTm n) : Fm PTm n := .all
  (lt (var 0) (succ (Syn.shift d)) ⟶
    bounded (coefficient (Syn.shift C) (Syn.shift d) (var 0)) (unit (var 0)) (unit (Syn.shift p)) ⋏
    bounded (coefficient (Syn.shift C) (Syn.shift d) (var 0)) (Syn.shift M) (unit (var 0)))
ipra_subst coefficientCaps [Syn.shift_subst,Syn.subst_shift]

private theorem coefficient_caps_at (C d M p j : PTm n) (h : Γ ⊢[PRAAx] coefficientCaps C d M p)
    (hj : Γ ⊢[PRAAx] lt j (succ d)) :
    Γ ⊢[PRAAx] bounded (coefficient C d j) (unit j) (unit p) ⋏ bounded (coefficient C d j) M (unit j) := by
  apply Prf.impE _ hj
  simpa only [coefficientCaps,Fm.subst_imp,Fm.subst_and,subst_lt,subst_bounded,subst_unit,subst_coefficient,
    PTm.subst_succ,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using h.allE j

private theorem unit_power_bound (z j : PTm n) (hz : Γ ⊢[PRAAx] bounded z one one) :
    Γ ⊢[PRAAx] bounded (power z j) one one :=
  bound_congr (.eqRefl _) (LeanProofs.IPRA.AnalyticNumberTheory.Order.pw_one_base j)
    (.eqRefl _) (bounded_power_integer z one j hz)

private theorem term_bound (C d z j A D : PTm n) (hz : Γ ⊢[PRAAx] bounded z one one)
    (hd : Γ ⊢[PRAAx] le one D) (hc : Γ ⊢[PRAAx] bounded (coefficient C d j) A D) :
    Γ ⊢[PRAAx] bounded (inst2 termBody j (GaussianRationalPowerExpansion.data C d z)) A D :=
  bound_congr (term_body_at C d z j).eqSymm (Common.mul_one_right A) (.eqRefl _)
    (bounded_product_one_right hd hc (unit_power_bound z j hz))

private theorem prefix_bound (C d z L M p : PTm n) (hL : Γ ⊢[PRAAx] le L (succ d))
    (hz : Γ ⊢[PRAAx] bounded z one one) (h : Γ ⊢[PRAAx] coefficientCaps C d M p) :
    Γ ⊢[PRAAx] bounded (sum termBody L (GaussianRationalPowerExpansion.data C d z)) (unit L) (unit p) := by
  apply growing_sum
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift L) :: Γ.map Fm.shift
  let i : PTm (n+1) := var 0
  let D := Syn.shift d
  let X := Syn.shift C
  let Z := Syn.shift z
  let P := Syn.shift p
  let A := Syn.shift M
  have hL' : Δ ⊢[PRAAx] le (Syn.shift L) (succ D) := by simpa [Δ,D,Fm.shift,Syn.shift] using hL.shift.wk
  have hZ : Δ ⊢[PRAAx] bounded Z one one := by simpa [Δ,Z,Fm.shift,Syn.shift] using hz.shift.wk
  have caps : Δ ⊢[PRAAx] coefficientCaps X D A P := by
    simpa only [Δ,X,D,A,P,Fm.shift,Syn.shift,subst_coefficientCaps] using h.shift.wk
  have c := (coefficient_caps_at X D A P i caps (lt_of_lt_of_le Prf.hyp0 hL')).andE₁
  simpa only [Δ,i,D,X,Z,P,Syn.shift,GaussianRationalPowerExpansion.subst_data] using
    term_bound X D Z i (unit i) (unit P) hZ (unit_positive P) c

private theorem suffix_bound (C d z L K M p : PTm n) (hK : Γ ⊢[PRAAx] le (L+K) (succ d))
    (hz : Γ ⊢[PRAAx] bounded z one one) (h : Γ ⊢[PRAAx] coefficientCaps C d M p) :
    Γ ⊢[PRAAx] bounded (sum (offB termBody) K (pairT L (GaussianRationalPowerExpansion.data C d z))) (two*M) (unit L) := by
  apply decaying_sum _ _ _ _ _ (unit_positive L)
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift K) :: Γ.map Fm.shift
  let i : PTm (n+1) := var 0
  let D := Syn.shift d
  let X := Syn.shift C
  let Z := Syn.shift z
  let P := Syn.shift p
  let A := Syn.shift M
  let S := Syn.shift L
  have hK' : Δ ⊢[PRAAx] le (S+Syn.shift K) (succ D) := by simpa [Δ,D,S,Fm.shift,Syn.shift] using hK.shift.wk
  have hZ : Δ ⊢[PRAAx] bounded Z one one := by simpa [Δ,Z,Fm.shift,Syn.shift] using hz.shift.wk
  have caps : Δ ⊢[PRAAx] coefficientCaps X D A P := by
    simpa only [Δ,X,D,A,P,Fm.shift,Syn.shift,subst_coefficientCaps] using h.shift.wk
  have step : Δ ⊢[PRAAx] lt (S+i) (S+Syn.shift K) :=
    le_congr (add_succ S i) (.eqRefl _) (add_le_add_left S Prf.hyp0)
  have live : Δ ⊢[PRAAx] lt (S+i) (succ D) := lt_of_lt_of_le step hK'
  have c := (coefficient_caps_at X D A P (S+i) caps live).andE₂
  have b := term_bound X D Z (S+i) A (unit (S+i)) hZ (unit_positive (S+i)) c
  have eq := offset_at (Γ := Δ) termBody S i (GaussianRationalPowerExpansion.data X D Z)
  have radius : Δ ⊢[PRAAx] unit (S+i) ≐ unit S*unit i := pw_add two S i
  simpa only [Δ,i,D,X,Z,A,S,Syn.shift,subst_pairT,subst_unit,GaussianRationalPowerExpansion.subst_data] using
    bound_congr eq.eqSymm (.eqRefl _) radius b

/-- On the whole normalized middle disk the defect is within 2^-k,
with independent local Cauchy caps on every degree. -/
theorem evaluate_from_two_caps (C d z M k : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ d)
    (hz : Γ ⊢[PRAAx] bounded z one one) (h : Γ ⊢[PRAAx] coefficientCaps C d M (inputPrecision M k)) :
    Γ ⊢[PRAAx] bounded (evaluate C z) one (unit k) := by
  let L := splitDegree M k
  let N := succ d
  let p := inputPrecision M k
  let E := unit (succ k)
  let x := GaussianRationalPowerExpansion.data C d z
  let f := termBody
  have hE : Γ ⊢[PRAAx] le one E := unit_positive (succ k)
  have pay : Γ ⊢[PRAAx] le (unit L*E) (one*unit p) :=
    le_congr (head_payment M k).eqSymm (one_mul _).eqSymm (le_refl (unit p))
  have shrink : Γ ⊢[PRAAx] E ≐ two*unit k := (pw_succ two k).eqTrans (mul_comm _ _)
  have e := evaluate_power_sum (Γ := Γ) C d z hC
  refine .orE (le_total L N) ?_ ?_
  · let Δ := le L N :: Γ
    let K := monus N L
    have hL : Δ ⊢[PRAAx] le L N := Prf.hyp0
    have split := eq_add_of_le hL
    have hK : Δ ⊢[PRAAx] le (L+K) N := le_congr split (.eqRefl _) (le_refl N)
    have head : Δ ⊢[PRAAx] bounded (sum f L x) one E :=
      bounded_radius_mono _ _ _ _ _ (unit_positive p) hE.wk pay.wk (prefix_bound C d z L M p hL hz.wk h.wk)
    have tail : Δ ⊢[PRAAx] bounded (sum (offB f) K (pairT L x)) one E :=
      bounded_radius_mono _ _ _ _ _ (unit_positive L) hE.wk
        (le_congr (.eqRefl _) (one_mul _).eqSymm (tail_payment M k).wk)
        (suffix_bound C d z L K M p hK hz.wk h.wk)
    have both := bounded_sum_same _ _ _ _ _ hE.wk head tail
    have combined := bounded_radius_mono _ _ _ _ _ hE.wk (unit_positive k)
      (le_congr (by ipra_ring) ((one_mul E).eqTrans shrink.wk).eqSymm (le_refl (two*unit k))) both
    have read := (sum_index_congr f split (.eqRefl x)).eqTrans (GaussianRationalMatrixFiniteSums.sum_split f L K x)
    exact bound_congr (read.eqSymm.eqTrans e.wk.eqSymm) (.eqRefl _) (.eqRefl _) combined
  · let Δ := le N L :: Γ
    have hN : Δ ⊢[PRAAx] le N L := Prf.hyp0
    have room := pw_le_pw_exp Common.one_le_two hN
    have b := prefix_bound (Γ := Δ) C d z N M p (le_refl N) hz.wk h.wk
    have bp : Δ ⊢[PRAAx] bounded (sum f N x) one E := bounded_radius_mono _ _ _ _ _ (unit_positive p) hE.wk
      (le_trans (mul_le_mul_right E room) pay.wk) b
    have fine : Δ ⊢[PRAAx] le (unit k) E :=
      pw_le_pw_exp Common.one_le_two (le_succ_self k)
    exact bound_congr e.wk.eqSymm (.eqRefl _) (.eqRefl _)
      (GaussianCoefficientNameBounds.bounded_radius_mono_den (unit_positive k) fine bp)

/-- The same polynomial bounded on the inner and outer circles is
dyadically small throughout the closed middle disk. -/
theorem evaluate_from_two_circles (C d z M k : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d)
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients C d (succ d))
    (hz : Γ ⊢[PRAAx] bounded z one one)
    (inner : Γ ⊢[PRAAx] evaluatedCircle C (radiusPoint one two) one (unit (inputPrecision M k)))
    (outer : Γ ⊢[PRAAx] evaluatedCircle C (radiusPoint two one) M one) :
    Γ ⊢[PRAAx] bounded (evaluate C z) one (unit k) := by
  apply evaluate_from_two_caps C d z M k hC hz
  unfold coefficientCaps
  ipra_enter [live] with [hC,inner,outer] using
    [subst_length, subst_evaluatedCircle, subst_radiusPoint, subst_unit, subst_inputPrecision]
  let j : PTm (n+1) := var 0
  let D := Syn.shift d
  let F := Syn.shift C
  let A := Syn.shift M
  let p := inputPrecision A (Syn.shift k)
  have can := hcan.allOpen.wk.impE live
  let Δ := lt j (succ D) :: Γ.map Fm.shift
  have onePower : Δ ⊢[PRAAx] pw (one : PTm (n+1)) j ≐ one :=
    LeanProofs.IPRA.AnalyticNumberTheory.Order.pw_one_base j
  have small := coefficient_bound F D j one two one (unit p) hC live can
    (le_refl one) Common.one_le_two (unit_positive p) inner
  have large := coefficient_bound F D j two one A one hC live can
    Common.one_le_two (le_refl one) (le_refl one) outer
  exact .andI
    (bound_congr (.eqRefl _) (Common.mul_one_right _) ((congrMul onePower (.eqRefl _)).eqTrans (one_mul _)) small)
    (bound_congr (.eqRefl _) ((congrMul onePower (.eqRefl _)).eqTrans (one_mul _)) (Common.mul_one_right _) large)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderTwoRadiusPropagation
