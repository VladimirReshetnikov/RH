import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedChange

/-! Pay a local change of short columns inside the same monic quotient.
D is the combined determinant of the two changes and U witnesses
that D divides p^v. Its coefficient rows suffice for the local test.
The original and changed determinants need no separate norm identity. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedIndex

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open Primes (prime)
open RationalArgmin (rationalEq rationalEq_congr)
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (embed_eq_iff embed_equal embed_multiply)
open RationalMonicConvolutionNorm (norm_multiply_remainder)
open RationalMonicScalarNorm (norm subst_norm)
open RationalMonicSplitProduct (productRemainder)
open RationalPrimeValuation (ratio)
open TerminalLocalCompanion (rows)
open TerminalLocalConstant (constant shape scalar)
open TerminalLocalStandard (integral_norm)
open TerminalWeightedChange (cleared)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def divisor (p F m X Y D U : PTm n) (v : ZT n) :=
  rowShape D m zero ⋏ rowShape U m zero ⋏ rows p U m ⋏
    Y ≐ productRemainder F D X m ⋏
    productRemainder F D U m ≐ constant (ratio p v.pos v.neg) m

private theorem norm_congr (F m : PTm n) {A B : PTm n} (e : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] norm F A m ≐ norm F B m := by
  ipra_congr (norm (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl F,e,.eqRefl m]

theorem commute (x y d u s : PTm n)
    (a : Γ ⊢[PRAAx] rationalEq y (multiply d x))
    (b : Γ ⊢[PRAAx] rationalEq s (multiply d u)) :
    Γ ⊢[PRAAx] rationalEq (multiply s x) (multiply y u) := by
  have left := (embed_equal _ _ b).eqTrans (embed_multiply _ _)
  have right := (embed_equal _ _ a).eqTrans (embed_multiply _ _)
  refine (embed_eq_iff _ _).iffMp ((embed_multiply _ _).eqTrans
    ((qmul_congr left (.eqRefl _)).eqTrans ?_))
  exact (qmul_associative _ _ _).eqTrans
    ((qmul_congr (.eqRefl _) (qmul_commutative _ _)).eqTrans
      ((qmul_associative _ _ _).eqSymm.eqTrans ((qmul_congr right.eqSymm (.eqRefl _)).eqTrans
        (embed_multiply _ _).eqSymm)))

theorem of_divisor (p F m X Y D U : PTm n) (v : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hF : Γ ⊢[PRAAx] rowShape F m zero)
    (hX : Γ ⊢[PRAAx] rowShape X m zero) (f : Γ ⊢[PRAAx] rows p F m)
    (a : Γ ⊢[PRAAx] divisor p F m X Y D U v) :
    Γ ⊢[PRAAx] cleared p m (norm F X m) (norm F Y m) (norm F U m) v := by
  unfold divisor at a
  ipra_rcases a as ⟨hD,hU,hu,change,pay⟩
  have y := rationalEq_congr (norm_congr F m change).eqSymm (.eqRefl _)
    (norm_multiply_remainder F D X m hm len hF hD hX)
  have t := rationalEq_congr (norm_congr F m pay) (.eqRefl _)
    (norm_multiply_remainder F D U m hm len hF hD hU)
  have z := scalar F m (ratio p v.pos v.neg) hm hF
  exact .andI (integral_norm _ _ _ _ hp hm hF hU f hu) (commute _ _ _ _ _ y
    ((embed_eq_iff _ _).iffMp ((embed_equal _ _ z).eqSymm.eqTrans (embed_equal _ _ t))))

theorem of_identity (p F m X Y U : PTm n) (v : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hF : Γ ⊢[PRAAx] rowShape F m zero)
    (hX : Γ ⊢[PRAAx] rowShape X m zero) (hY : Γ ⊢[PRAAx] rowShape Y m zero)
    (hU : Γ ⊢[PRAAx] rowShape U m zero) (f : Γ ⊢[PRAAx] rows p F m) (hu : Γ ⊢[PRAAx] rows p U m)
    (e : Γ ⊢[PRAAx] productRemainder F (constant (ratio p v.pos v.neg) m) X m ≐ productRemainder F Y U m) :
    Γ ⊢[PRAAx] cleared p m (norm F X m) (norm F Y m) (norm F U m) v := by
  let c := ratio p v.pos v.neg
  have left := norm_multiply_remainder F (constant c m) X m hm len hF (shape _ _) hX
  have right := norm_multiply_remainder F Y U m hm len hF hY hU
  have eq := (embed_equal _ _ left).eqSymm.eqTrans
    (embed_equal _ _ (rationalEq_congr (norm_congr F m e).eqSymm (.eqRefl _) right))
  refine .andI (integral_norm _ _ _ _ hp hm hF hU f hu) ((embed_eq_iff _ _).iffMp ?_)
  exact (embed_multiply _ _).eqTrans
    ((qmul_congr (embed_equal _ _ (scalar F m c hm hF)).eqSymm (.eqRefl _)).eqTrans
      ((embed_multiply _ _).eqSymm.eqTrans eq))

#print axioms of_divisor
#print axioms of_identity

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedIndex
