import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexTraceLattice

/-! The gamma test can be proved by an ordinary polynomial quotient
identity even when the gamma coefficients have different rational codes
from the output of the reduction program. -/

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialMonicCompanion (monic_head monic_length values_length)
open GaussianRationalHorner (canonical_congr)
open GaussianRationalMonicProductRemainder (productDecomposition reduced_product_coefficients)
open GaussianRationalSyntheticDivision (canonicalCoefficients)
open RationalGaussianEmbedding (embed_canonical)
open RationalMonicExactEmbeddingCap (polynomial)
open RationalMonicScalarRemainderSpecialization (scalarRows subst_scalarRows)
open RationalPolynomialGaussianEmbedding (coefficients coefficients_length)
open TerminalCorrectedGram (Data)
open TerminalCrossScalar (rows subst_rows)
open TerminalIndexSplit (represents paired paired_of_coefficients subst_agrees subst_reducedPair identity identity_of_blocks)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem canonical_rows (A m : PTm n) :
    Γ ⊢[PRAAx] canonicalCoefficients (scalarRows (rows A m) m) := by
  unfold canonicalCoefficients
  ipra_enter [hi] using [subst_scalarRows,subst_rows]
  ipra_rw [values_length _ _ _] at hi
  exact canonical_congr (TerminalCrossScalar.read _ _ _ hi) (embed_canonical _)

def gammaModulo (a : Data n) (X Y d W : PTm n) :=
  productDecomposition (polynomial a.F a.degree)
    (coefficients X (succ d)) (coefficients Y (succ d)) W (scalarRows a.G a.degree)

theorem gamma_modulo (a : Data n) (X Y d W w : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hw : Γ ⊢[PRAAx] length W ≐ succ w)
    (g : Γ ⊢[PRAAx] gammaModulo a X Y d W) :
    Γ ⊢[PRAAx] paired a.F a.G (residue a.modulus a.degree X d) (residue a.modulus a.degree Y d) a.degree := by
  have x := representative a.modulus a.degree X d hm
  have y := representative a.modulus a.degree Y d hm
  unfold represents at x y
  apply paired_of_coefficients _ _ _ _ _ hm
  ipra_rw [x,y] using [subst_agrees,subst_reducedPair]
  exact reduced_product_coefficients _ _ _ _ _ a.degree d d w hm (monic_length _ _ _) (monic_head _ _ _)
    (coefficients_length _ _) (coefficients_length _ _) hw (values_length _ _ _)
    (canonical_rows _ _) g

theorem computed_modulo (a : Data n) (k d P Q A B X Y W w : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hk : Γ ⊢[PRAAx] le k a.columnCount)
    (hw : Γ ⊢[PRAAx] a.entryDegree ≐ d+d)
    (v : Γ ⊢[PRAAx] paired a.F (twisted a P Q d).D a.D a.Z a.degree)
    (len : Γ ⊢[PRAAx] length W ≐ succ w) (g : Γ ⊢[PRAAx] gammaModulo a X Y d W) :
    Γ ⊢[PRAAx] identity a k (leftProgram P A X k d a.rowCount a.columnCount)
      (rightProgram Q B Y k d a.rowCount a.columnCount) A d B d := by
  have x := basis_factor a.modulus a.degree A k d X a.columnCount hm hk
  have y := basis_factor a.modulus a.degree B k d Y a.columnCount hm hk
  have f := forward_program a P Q (basis A k d X a.columnCount) (basis B k d Y a.columnCount) d hm hw
  exact identity_of_blocks a k _ _ A d B d _ _ _ _ _ hm v (gamma_modulo a X Y d W w hm len g) x y f

#print axioms canonical_rows
#print axioms gamma_modulo
#print axioms computed_modulo

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
