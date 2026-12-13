import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicTowerSubstitutionRows
import IPRADerivations.DiophantineNumberTheory.Coprime

/-! A divisibility test at the absolute numerator. If the Gaussian
embedding of a rational code x is r times the embedding of an integer
code y, then r divides the absolute numerator of x, even for an
unreduced presentation of x. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerSubstitution

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat)
open GaussianRationalHorner (scalar_congr)
open GaussianRationalSyntheticBounds (natCode natCode_represents)
open GaussianRationalNaturalScale (natScale natScale_as_product)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianExponentialRealPartMajorant (embed_natural)
open RationalArithmetic (multiply represents)
open RationalNormalForm (absolute_scale_right)
open RationalGaussianEmbedding (embed embed_multiply rational_equal_of_embed rational_cross)
open RationalRepresentations (represents_self represents_multiply)
open RationalSupMetric (denominatorOf numeratorOf)
open CyclotomicRowsIntegerScalars (integer_natCode integer_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem embed_scale (t y : PTm n) :
    Γ ⊢[PRAAx] embed (multiply (natCode t) y) ≐ natScale t (embed y) :=
  (embed_multiply _ _).eqTrans ((qmul_congr (embed_natural _) (.eqRefl _)).eqTrans
    (natScale_as_product _ _).eqSymm)

private theorem product_numerator (r y : PTm n) (hy : Γ ⊢[PRAAx] denominatorOf y ≐ one) :
    Γ ⊢[PRAAx] zabs (numeratorOf (multiply (natCode r) y)) ≐ r * zabs (numeratorOf y) := by
  let v := multiply (natCode r) y
  have dv := integer_multiply _ _ (integer_natCode r) hy
  have p : Γ ⊢[PRAAx] represents v (ZT.ofNat r * numeratorOf y) one :=
    scalar_congr (.eqRefl _) (ZT.derive rfl) ((one_mul _).eqTrans hy)
      (represents_multiply _ _ _ _ _ _ (natCode_represents r) (represents_self y))
  have a := (absolute_scale_right (numeratorOf v) one).eqSymm.eqTrans
    ((zabs_congr (ZT.toZ_eq p).symm).eqTrans (absolute_scale_right _ _))
  exact (Common.mul_one_right _).eqSymm.eqTrans (a.eqTrans
    ((congrMul (Foundations.GapDecision.zabs_mul _ _) dv).eqTrans ((Common.mul_one_right _).eqTrans
      (congrMul (zabs_ofNat _) (.eqRefl _)))))

theorem numerator_scale (x r y : PTm n) (hy : Γ ⊢[PRAAx] denominatorOf y ≐ one)
    (h : Γ ⊢[PRAAx] embed x ≐ natScale r (embed y)) :
    Γ ⊢[PRAAx] zabs (numeratorOf x) ≐ r * (zabs (numeratorOf y) * denominatorOf x) := by
  let v := multiply (natCode r) y
  have dv := integer_multiply _ _ (integer_natCode r) hy
  have eq := rational_equal_of_embed x v (h.eqTrans (embed_scale _ _).eqSymm)
  have cross := (absolute_scale_right (numeratorOf x) (denominatorOf v)).eqSymm.eqTrans
    ((zabs_congr (ZT.toZ_eq (rational_cross x v eq))).eqTrans
      (absolute_scale_right (numeratorOf v) (denominatorOf x)))
  exact (Common.mul_one_right _).eqSymm.eqTrans ((congrMul (.eqRefl _) dv.eqSymm).eqTrans
    (cross.eqTrans ((congrMul (product_numerator _ _ hy) (.eqRefl _)).eqTrans (by ipra_ring))))

theorem numerator_dvd (x r y : PTm n) (hr : Γ ⊢[PRAAx] le one r)
    (hy : Γ ⊢[PRAAx] denominatorOf y ≐ one)
    (h : Γ ⊢[PRAAx] embed x ≐ natScale r (embed y)) :
    Γ ⊢[PRAAx] dvd r (zabs (numeratorOf x)) :=
  dvd_of_eq' (Common.pos_of_one_le hr) (numerator_scale x r y hy h)

#print axioms embed_scale
#print axioms numerator_scale
#print axioms numerator_dvd

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerSubstitution
