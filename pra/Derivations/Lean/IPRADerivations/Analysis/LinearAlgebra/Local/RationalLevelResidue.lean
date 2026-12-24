import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectRestore
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectRight
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCosetWidth

/-! # Recovering an adjugate lattice from bounded residue data

For b = |det R| > 0, store b and the residue key of R modulo b.
The kernel of the decoded matrix modulo b has integral changes of
basis in both directions with the columns of the scaled inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalLevelResidue

open_ipra
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalCosetCode (width adj_width weight_le)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralAdjugate (weight subst_weight adj subst_adj integral)
open RationalIntegralBlocks (integerRect integer_mul integer_zero integer_identity)
open RationalLatticeBox (rectKey subst_rectKey rectKey_same rectKey_mul_right rectKey_quotient
  rectKey_lt rectQuotient subst_rectQuotient readRect subst_readRect readRect_integer rectKey_readRect)
open RationalLocalInversion (scaleMat scaleMat_mul_left scaleMat_mul_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub_zero_right)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {b W V X Y q p k R d : PTm n}

def multiple (b V X q p k : PTm n) :=
  rectQuotient b (matMul V X q p k) (zeroMat q k) q k

ipra_subst multiple [subst_rectQuotient,subst_matMul,subst_zeroMat]

/-- Equal residue keys transport a congruence for any number of columns. -/
theorem transfer (hb : Γ ⊢[PRAAx] le one b)
    (iv : Γ ⊢[PRAAx] integerRect V q p) (iw : Γ ⊢[PRAAx] integerRect W q p)
    (same : Γ ⊢[PRAAx] rectKey V q p b ≐ rectKey W q p b)
    (ix : Γ ⊢[PRAAx] integerRect X p k) (iy : Γ ⊢[PRAAx] integerRect Y q k)
    (eq : Γ ⊢[PRAAx] matEq (matMul W X q p k) (scaleMat (natCode b) Y q k) q k) :
    Γ ⊢[PRAAx] integerRect (multiple b V X q p k) q k ⋏
      matEq (matMul V X q p k) (scaleMat (natCode b) (multiple b V X q p k) q k) q k := by
  have a := rectKey_mul_right hb iv iw ix same
  have z := rectKey_same hb (integer_mul iw ix) (integer_zero q k) iy
    (matEq_trans (matSub_zero_right _ _ _) eq)
  have h := rectKey_quotient hb (integer_mul iv ix) (integer_zero q k) (a.eqTrans z)
  exact .andI h.andE₁ (matEq_trans (matEq_symm (matSub_zero_right _ _ _)) h.andE₂)

def decode (d b key : PTm n) := RationalLevelBasis.basis (readRect b d d key) d d b
def key (R d : PTm n) := rectKey R d d (weight R d)
def encoded (R d : PTm n) := decode d (weight R d) (key R d)

def toAdj (R d : PTm n) :=
  let b := weight R d
  let V := readRect b d d (key R d)
  RationalKernelProduct.read (RationalLevelBasis.left V d d b) (adj R d)
    (multiple b V (adj R d) d d d) d d d

def fromAdj (R d : PTm n) := multiple (weight R d) R (encoded R d) d d d

ipra_subst decode [RationalLevelBasis.subst_basis,subst_readRect]
ipra_subst key [subst_rectKey,subst_weight]
ipra_subst encoded [subst_decode,subst_weight,subst_key]
ipra_subst toAdj [RationalKernelProduct.subst_read,RationalLevelBasis.subst_left,
  subst_weight,subst_readRect,subst_key,subst_adj,subst_multiple]
ipra_subst fromAdj [subst_multiple,subst_weight,subst_encoded]

theorem key_lt (nz : Γ ⊢[PRAAx] nonzero (determinant R d)) :
    Γ ⊢[PRAAx] lt (key R d) (pw (pw (weight R d) d) d) :=
  rectKey_lt (M := weight R d) R d d nz

theorem decode_spec (d key : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] integerMatrix (decode d b key) d ⋏ nonzero (determinant (decode d b key) d) := by
  have h := RationalLevelBasis.index (readRect_integer b d d key) hb (le_refl d)
  exact .andI h.andE₁ h.andE₂.andE₁

theorem toAdj_spec (ir : Γ ⊢[PRAAx] integerMatrix R d)
    (nz : Γ ⊢[PRAAx] nonzero (determinant R d)) :
    Γ ⊢[PRAAx] integerRect (toAdj R d) d d ⋏
      matEq (matMul (encoded R d) (toAdj R d) d d d) (adj R d) d d := by
  have hb : Γ ⊢[PRAAx] le one (weight R d) := nz
  have iv := readRect_integer (Γ := Γ) (weight R d) d d (key R d)
  have h := (RationalLevelBasis.spec iv hb (le_refl d)).andE₁
  have ia := integral ir nz
  have a := transfer hb iv ir (rectKey_readRect R d d hb) ia (integer_identity d)
    (RationalIntegralAdjugate.right ir nz)
  exact RationalKernelProduct.recover hb h ia a.andE₁ a.andE₂

theorem fromAdj_spec (ir : Γ ⊢[PRAAx] integerMatrix R d)
    (nz : Γ ⊢[PRAAx] nonzero (determinant R d)) :
    Γ ⊢[PRAAx] integerRect (fromAdj R d) d d ⋏
      matEq (matMul (adj R d) (fromAdj R d) d d d) (encoded R d) d d := by
  have hb : Γ ⊢[PRAAx] le one (weight R d) := nz
  have iv := readRect_integer (Γ := Γ) (weight R d) d d (key R d)
  have h := RationalLevelBasis.spec iv hb (le_refl d)
  have a := transfer hb ir iv (rectKey_readRect R d d hb).eqSymm h.andE₁.andE₂.andE₁ h.andE₂
    h.andE₁.andE₂.andE₂.andE₂.andE₂.andE₁
  refine .andI a.andE₁ ?_
  exact ipra_chain matEq_trans [
    scaleMat_mul_right (natCode (weight R d)) (ratInv R d) (fromAdj R d) d d d,
    matEq_symm (scaleMat_mul_left (natCode (weight R d)) (ratInv R d) (fromAdj R d) d d d),
    matMul_congr_right (ratInv R d) d d d (matEq_symm a.andE₂),
    matMul_inverse_pair_left (encoded R d) d (ratInv_mul_left R d nz)]

theorem encoded_weight (ir : Γ ⊢[PRAAx] integerMatrix R d)
    (nz : Γ ⊢[PRAAx] nonzero (determinant R d)) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] weight (encoded R d) d ≐ width R d := by
  have w := adj_width ir nz hd
  have na : Γ ⊢[PRAAx] nonzero (determinant (adj R d) d) :=
    le_congr (.eqRefl _) w.eqSymm (pw_one_le nz (pred d))
  have i := decode_spec (b := weight R d) d (key R d) nz
  have a := toAdj_spec ir nz
  have b := fromAdj_spec ir nz
  exact (le_antisymm (weight_le i.andE₁ a.andE₁ (integral ir nz) na a.andE₂)
    (weight_le (integral ir nz) b.andE₁ i.andE₁ i.andE₂ b.andE₂)).eqTrans w

#print axioms transfer
#print axioms key_lt
#print axioms decode_spec
#print axioms toAdj_spec
#print axioms fromAdj_spec
#print axioms encoded_weight

end LeanProofs.IPRA.Analysis.RationalLevelResidue
