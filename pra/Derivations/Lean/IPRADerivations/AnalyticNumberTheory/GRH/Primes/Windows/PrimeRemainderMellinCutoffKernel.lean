import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinDirichletAtom
import IPRADerivations.Analysis.Euler.Integration.Parameters.GaussianEulerPowerInputProperness

/-! The explicit Dirichlet atom and upper correction on a grid
starting at one and ending at the common integer cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinCutoffKernel

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_one)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNamedDifferenceQuotient (separated inverse_bound)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_same distance_triangle_same)
open GaussianRationalHorner (qadd qmul qzero qadd_canonical positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalReciprocal (bounded_product_one)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr qmul_zero_left)
open GaussianReciprocalHorner (qmul_one_right)
open PrimeRemainderMellinActivePrimitive (primitive offset)
open PrimeRemainderMellinDirichletAtom (endpoint atom from_prime endpoint_difference)
open PrimeRemainderMellinHinge (paired pairedPrimitive)
open PrimeRemainderMellinPowerSum (primitiveDiff boundary)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def mask (m T : PTm n) : PTm n := eqb (monus m T) zero
def cutoffKernel (p z B m b T : PTm n) : PTm n :=
  qmul (radiusPoint (mask m T) one)
    (qadd (endpoint p z B m (T*b) b) (atom p z B m one))
def cost (B T : PTm n) : PTm n := B*(two*(T+one))+two*(B*B)

private theorem paired_congr (p z B m b : PTm n) {a a' N N' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hN : Γ ⊢[PRAAx] N ≐ N') :
    Γ ⊢[PRAAx] pairedPrimitive p z B m a b N ≐ pairedPrimitive p z B m a' b N' := by
  ipra_congr (pairedPrimitive (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7) with
    [.eqRefl p,.eqRefl z,.eqRefl B,.eqRefl m,ha,.eqRefl b,hN] using
    [pairedPrimitive,paired,primitiveDiff,boundary,GaussianEulerPowerIncrement.point]

private theorem endpoint_congr (p z B m b : PTm n) {a a' : PTm n} (ha : Γ ⊢[PRAAx] a ≐ a') :
    Γ ⊢[PRAAx] endpoint p z B m a b ≐ endpoint p z B m a' b := by
  ipra_congr (endpoint (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6) with
    [.eqRefl p,.eqRefl z,.eqRefl B,.eqRefl m,ha,.eqRefl b] using [endpoint,paired,GaussianEulerPowerIncrement.point]

private theorem atom_rescale (p z B m b : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hb : Γ ⊢[PRAAx] le one b)
    (s : Γ ⊢[PRAAx] separated z B) (s' : Γ ⊢[PRAAx] separated (shifted z B) B) :
    Γ ⊢[PRAAx] distanceBounded (atom p z B (b*m) b) (atom p z B m one) (two*(B*B)) (unit p) := by
  let U := unit p
  have hU : Γ ⊢[PRAAx] le one U := unit_positive p
  have compare : Γ ⊢[PRAAx] (b*m)*one ≐ b*m := Common.mul_one_right _
  have power := GaussianEulerPowerInputProperness.original_power_observations p p (shifted z B) B (b*m) b m one
    s.andE₁ (.andI (positive_product _ _ hb hm) hb) (.andI hm (le_refl _)) compare
  have raw := distance_radius_mono _ _ _ _ two U (positive_product _ _ hU hU) hU
    (le_congr (by ipra_ring) (.eqRefl _) (le_refl _)) power
  have bounds := bounded_product_one (inverse_bound z B s) (inverse_bound (shifted z B) B s')
  exact distance_congr (.eqRefl _) (.eqRefl _) (mul_comm _ _) (.eqRefl _) (distance_mul_left_one hU bounds raw)

private theorem cancel_left_le {a u v : PTm n} (h : Γ ⊢[PRAAx] le (a+u) (a+v)) :
    Γ ⊢[PRAAx] le u v :=
  le_of_eq_add (add_left_cancel ((eq_add_of_le h).eqTrans (add_assoc _ _ _)))

/-- At a grid from one to T, an individual original primitive agrees
with its cutoff-masked Dirichlet atom and explicit upper endpoint. -/
theorem centered_cutoff (p z B m b N T : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hb : Γ ⊢[PRAAx] le one b) (endAt : Γ ⊢[PRAAx] b+N ≐ T*b)
    (s : Γ ⊢[PRAAx] separated z B) (s' : Γ ⊢[PRAAx] separated (shifted z B) B) :
    Γ ⊢[PRAAx] distanceBounded (primitive p z B m b b N) (cutoffKernel p z B m b T) (cost B T) (unit p) := by
  let L := offset b b m
  let K := monus N L
  let A := b+L
  let U := unit p
  let C := B*(two*(T+one))
  let E := two*(B*B)
  let far := endpoint p z B m (T*b) b
  let low := atom p z B m one
  have hU : Γ ⊢[PRAAx] le one U := unit_positive p
  have hstart : Γ ⊢[PRAAx] b*m ≐ A :=
    eq_add_of_le (le_congr (Common.mul_one_right b) (.eqRefl _) (mul_le_mul_left b hm))
  refine .orE (lt_or_le T m) ?_ ?_
  · let Δ := lt T m :: Γ
    have ht : Δ ⊢[PRAAx] lt T m := Prf.hyp0
    have hN : Δ ⊢[PRAAx] le N L :=
      cancel_left_le (le_congr endAt.wk.eqSymm ((mul_comm m b).eqTrans hstart.wk) (mul_le_mul_right b (le_of_lt ht)))
    have empty : Δ ⊢[PRAAx] K ≐ zero := hN
    have left : Δ ⊢[PRAAx] primitive p z B m b b N ≐ qzero :=
      (paired_congr p z B m b (.eqRefl A) empty).eqTrans
        ((endpoint_difference p z B m A b zero).eqTrans
          ((qsub_congr (endpoint_congr p z B m b (add_zero A)) (.eqRefl _)).eqTrans
            (GaussianCoefficientNormOrder.qsub_self _)))
    have maskZero : Δ ⊢[PRAAx] mask m T ≐ zero :=
      eqb_zero_of_gt (Common.one_le_monus_of_lt T m ht)
    have right : Δ ⊢[PRAAx] cutoffKernel p z B m b T ≐ qzero :=
      (qmul_congr ((radius_congr maskZero (.eqRefl _)).eqTrans
        (PrimeRemainderMellinPrimeRows.zero_radius one (le_refl _))) (.eqRefl _)).eqTrans (qmul_zero_left _)
    exact distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same hU.wk (zero_le _) (distance_refl_zero qzero U hU.wk))
  · let Δ := le m T :: Γ
    have ht : Δ ⊢[PRAAx] le m T := Prf.hyp0
    have hL : Δ ⊢[PRAAx] le L N :=
      cancel_left_le (le_congr ((mul_comm m b).eqTrans hstart.wk) endAt.wk.eqSymm (mul_le_mul_right b ht))
    have upper : Δ ⊢[PRAAx] b*m+K ≐ T*b :=
      (congrAdd hstart.wk (.eqRefl K)).eqTrans
        ((add_assoc b L K).eqTrans ((congrAdd (.eqRefl _) (eq_add_of_le hL).eqSymm).eqTrans endAt.wk))
    have maskOne : Δ ⊢[PRAAx] mask m T ≐ one := eqb_of_eq ht
    have right : Δ ⊢[PRAAx] qadd far low ≐ cutoffKernel p z B m b T :=
      ((qmul_one_right _ (qadd_canonical _ _)).eqSymm.eqTrans
        ((qmul_commutative _ _).eqTrans
          (qmul_congr (radius_one.eqSymm.eqTrans (radius_congr maskOne.eqSymm (.eqRefl _))) (.eqRefl _))))
    have first := from_prime p z B m b K T hm.wk hb.wk ht s.wk s'.wk
    have exactFirst := distance_congr (paired_congr p z B m b hstart.wk (.eqRefl K))
      (qadd_congr (endpoint_congr p z B m b upper) (.eqRefl _)) (.eqRefl _) (.eqRefl _) first
    have second : Δ ⊢[PRAAx] distanceBounded
        (qadd far (atom p z B (b*m) b)) (qadd far low) (zero+E) U :=
      GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ hU.wk
      (distance_refl_zero far U hU.wk) (atom_rescale p z B m b hm.wk hb.wk s.wk s'.wk)
    exact distance_congr (.eqRefl _) right
      (congrAdd (.eqRefl C) (zero_add E)) (.eqRefl _)
      (distance_triangle_same _ _ _ _ _ _ hU.wk exactFirst second)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinCutoffKernel
