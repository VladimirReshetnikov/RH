import IPRADerivations.Analysis.LinearAlgebra.Local.RationalComaximalSplit

/-! # Four simultaneous membership tests in an ideal

If mH + TI + SJ + RL is the identity, the four tests on mX, TX,
SX and RX suffice. Combine the four integral members after
multiplication by their respective coefficients. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBlockTriangular (matAdd subst_matAdd matAdd_congr_matEq)
open RationalCosetCode (latticeMem latticeMem_congr)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect subst_integerRect integer_add)
open RationalMatrixAlgebra (matEq subst_matEq matEq_symm matEq_trans matMul_congr_left)
open RationalMatrixDistributivity (matMul_add_left)
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_mul_left scaleMat_mul_right)
open RationalSelectedTests (algMul_assoc algMul_left_comm)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (algMul subst_algMul regRep regRep_add regRep_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E e d D A X T S R m H I J L U V Y Z : PTm n}

def bezoutFour (E e d T S R m H I J L : PTm n) :=
  integerRect H d one ⋏ integerRect I d one ⋏ integerRect J d one ⋏ integerRect L d one ⋏
    matEq (matAdd (matAdd (scaleMat (natCode m) H d one) (algMul E d T I) d one)
      (matAdd (algMul E d S J) (algMul E d R L) d one) d one) e d one

ipra_subst bezoutFour [subst_integerRect,subst_matEq,subst_matAdd,subst_scaleMat,
  subst_natCode,subst_algMul]

/-- An integral member Y representing UX. -/
private def contribution (E A d X U Y : PTm n) :=
  integerRect Y d one ⋏ latticeMem A d Y ⋏ matEq Y (algMul E d U X) d one

private theorem product_term (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (it : Γ ⊢[PRAAx] integerRect T d one) (ii : Γ ⊢[PRAAx] integerRect I d one)
    (mt : Γ ⊢[PRAAx] latticeMem A d (algMul E d T X)) :
    Γ ⊢[PRAAx] contribution E A d X (algMul E d T I) (algMul E d I (algMul E d T X)) := by
  have base := ord.andE₂.andE₁
  have comm := ord.andE₁.andE₁
  have tx := integer_product base it ix
  exact .andI (integer_product base ii tx) (.andI (ideal_left ord a ii tx mt)
    (matEq_trans (algMul_left_comm comm I T X) (matEq_symm (algMul_assoc comm.andE₁ T I X))))

private theorem scalar_term (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (ih : Γ ⊢[PRAAx] integerRect H d one)
    (mm : Γ ⊢[PRAAx] latticeMem A d (scaleMat (natCode m) X d one)) :
    Γ ⊢[PRAAx] contribution E A d X (scaleMat (natCode m) H d one)
      (algMul E d H (scaleMat (natCode m) X d one)) := by
  have mx := integer_scale m ix
  refine .andI (integer_product ord.andE₂.andE₁ ih mx) (.andI (ideal_left ord a ih mx mm) ?_)
  exact ipra_chain matEq_trans [scaleMat_mul_left (natCode m) (regRep E d H) X d d one,
    matEq_symm (scaleMat_mul_right (natCode m) (regRep E d H) X d d one),
    matEq_symm (matMul_congr_left X d d one (regRep_scale (natCode m) E d H))]

private theorem pair_terms (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (p : Γ ⊢[PRAAx] contribution E A d X U Y)
    (q : Γ ⊢[PRAAx] contribution E A d X V Z) :
    Γ ⊢[PRAAx] contribution E A d X (matAdd U V d one) (matAdd Y Z d one) := by
  have add := ideal_add a.andE₁ a.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂
    p.andE₁ p.andE₂.andE₁ q.andE₁ q.andE₂.andE₁
  refine .andI (integer_add p.andE₁ q.andE₁) (.andI add ?_)
  exact ipra_chain matEq_trans [matAdd_congr_matEq p.andE₂.andE₂ q.andE₂.andE₂,
    matEq_symm (matMul_add_left (regRep E d U) (regRep E d V) X d d one),
    matEq_symm (matMul_congr_left X d d one (regRep_add E d U V))]

theorem ideal_bezout (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (it : Γ ⊢[PRAAx] integerRect T d one) (is' : Γ ⊢[PRAAx] integerRect S d one)
    (ir : Γ ⊢[PRAAx] integerRect R d one)
    (bez : Γ ⊢[PRAAx] bezoutFour E e d T S R m H I J L)
    (mm : Γ ⊢[PRAAx] latticeMem A d (scaleMat (natCode m) X d one))
    (mt : Γ ⊢[PRAAx] latticeMem A d (algMul E d T X))
    (ms : Γ ⊢[PRAAx] latticeMem A d (algMul E d S X))
    (mr : Γ ⊢[PRAAx] latticeMem A d (algMul E d R X)) :
    Γ ⊢[PRAAx] latticeMem A d X := by
  unfold bezoutFour at bez
  ipra_rcases bez as ⟨ih,ii,ij,il,split⟩
  have p := pair_terms ord a (scalar_term ord a ix ih mm) (product_term ord a ix it ii mt)
  have q := pair_terms ord a (product_term ord a ix is' ij ms) (product_term ord a ix ir il mr)
  have hd := ord.andE₂.andE₂.andE₂.andE₂
  have add := ideal_add a.andE₁ a.andE₂.andE₁ hd p.andE₁ p.andE₂.andE₁ q.andE₁ q.andE₂.andE₁
  exact latticeMem_congr a.andE₁ a.andE₂.andE₁ hd (integer_add p.andE₁ q.andE₁) ix
    (matEq_trans (matAdd_congr_matEq p.andE₂.andE₂ q.andE₂.andE₂)
      (split_product X ord.andE₁.andE₁.andE₁ split)) add

#print axioms subst_bezoutFour
#print axioms ideal_bezout

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
