import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedProgram

/-! When the target determinant already includes a global clearing
factor C, the local change only needs to divide C. This pays the
entire source gain at the prime with no further loss of index. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedClearing

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open GaussianRationalPowerAlgebra (qmul_commutative power_composition)
open GaussianRationalReciprocal (powerF power_zero)
open GaussianRationalSyntheticDivision (qmul_congr qone)
open GaussianReciprocalHorner (qmul_one_right)
open Primes (prime)
open RationalArgmin (rationalEq rationalEq_congr)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open RationalGaussianEmbedding (embed embed_congr embed_canonical embed_equal embed_eq_iff
  embed_one embed_multiply scalarOne)
open RationalIntegerNormalization (normalize subst_normalize)
open RationalMonicConvolutionNorm (norm_multiply_remainder)
open RationalMonicScalarNorm (norm subst_norm)
open RationalMonicSplitProduct (productRemainder)
open RationalPrimeValuation (ratio)
open RationalScalarPowerGaussianEmbedding (power power_embedding)
open TerminalCrossScalar (rows shaped)
open TerminalLocalBasis (field)
open TerminalLocalCoefficient (coefficients)
open TerminalLocalStandard (integral_norm)
open TerminalWeightedChange (cleared)
open TerminalWeightedIndex (commute)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem unit (p m : PTm n) : Γ ⊢[PRAAx] embed (power (ratio p zero zero) m) ≐ qone := by
  have e : Γ ⊢[PRAAx] ratio p zero zero ≐ scalarOne := by
    ipra_congr (normalize (ZT.ofNat (var 0)) (var 0) : PTm 1)
      with [pw_zero p] using [ratio,scalarOne,subst_normalize]
  have base := ((embed_congr e).eqTrans embed_one).eqTrans (power_zero qone).eqSymm
  exact (power_embedding _ _).eqTrans ((congrAp2 powerF (.eqRefl _) base).eqTrans
    ((power_composition _ _ _).eqTrans ((congrAp2 powerF (zero_mul _) (.eqRefl _)).eqTrans
      (power_zero _))))

theorem zero_index (p m X Y T : PTm n) (ht : Γ ⊢[PRAAx] integral p T)
    (e : Γ ⊢[PRAAx] rationalEq X (multiply Y T)) :
    Γ ⊢[PRAAx] cleared p m X Y T (ZT.ofNat zero) := by
  refine .andI ht ((embed_eq_iff _ _).iffMp ?_)
  exact (embed_multiply _ _).eqTrans ((qmul_congr (unit p m) (.eqRefl _)).eqTrans
    ((qmul_commutative _ _).eqTrans ((qmul_one_right _ (embed_canonical _)).eqTrans (embed_equal _ _ e))))

/-- Three exact tests in the common monic quotient. Z, C, D and U
are raw coefficient lists in the power basis. -/
def identities (p F m X Y Z C D U : PTm n) :=
  let f := rows F m
  let z := rows Z m
  let d := rows D m
  let c := rows C m
  coefficients p U m ⋏ X ≐ productRemainder f c z m ⋏
    Y ≐ productRemainder f d z m ⋏ c ≐ productRemainder f d (rows U m) m

def amount (F m A : PTm n) := norm (rows F m) (rows A m) m

theorem read (F m A B X : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (e : Γ ⊢[PRAAx] X ≐ productRemainder (rows F m) (rows A m) (rows B m) m) :
    Γ ⊢[PRAAx] rationalEq (norm (rows F m) X m) (multiply (amount F m A) (amount F m B)) := by
  have eq : Γ ⊢[PRAAx] norm (rows F m) X m ≐
      norm (rows F m) (productRemainder (rows F m) (rows A m) (rows B m) m) m := by
    ipra_congr (norm (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl (rows F m),e,.eqRefl m]
  exact rationalEq_congr eq.eqSymm (.eqRefl _)
    (norm_multiply_remainder _ _ _ _ hm (sequence_length _ _ _) (shaped _ _) (shaped _ _) (shaped _ _))

theorem global_factor (p F m X Y Z C D U : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (f : Γ ⊢[PRAAx] coefficients p F m)
    (a : Γ ⊢[PRAAx] identities p F m X Y Z C D U) :
    Γ ⊢[PRAAx] cleared p m (norm (rows F m) X m) (norm (rows F m) Y m) (amount F m U) (ZT.ofNat zero) := by
  unfold identities at a
  ipra_rcases a as ⟨hu,hx,hy,hc⟩
  have x := read _ _ _ _ _ hm hx
  have y := read _ _ _ _ _ hm hy
  have c := read _ _ _ _ _ hm hc
  have product := commute _ _ _ _ _ y c
  exact zero_index _ _ _ _ _
    (integral_norm _ _ _ _ hp hm (shaped _ _) (shaped _ _) (field _ _ _ f) (field _ _ _ hu))
    ((embed_eq_iff _ _).iffMp ((embed_equal _ _ x).eqTrans (embed_equal _ _ product)))

#print axioms global_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedClearing
