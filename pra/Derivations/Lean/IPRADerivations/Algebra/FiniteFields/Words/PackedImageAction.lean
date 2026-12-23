import IPRADerivations.Algebra.FiniteFields.Words.FieldImageAction
import IPRADerivations.Core.EvalTactics

/-! # Evaluate the residue action of a packed triangular row

The first field of the input is the same imageArgs packet as for the
integer sum. The second holds the tensor, scalar and vector data. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueIter)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueVectorSumFold
  (residueVectorSumFold subst_residueVectorSumFold)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector)
open LeanProofs.IPRA.Combinatorics.GaussianBinomialScaling (rowExponent rowExponent_le)

variable {k : ℕ} {Γ : List (Fm PTm k)}
variable {p f H z h μ b T i M B r : PTm k}

def imageActionArgs (x M P D c V : PTm k) :=
  pairT x (pairT (pairT M P) (pairT D (pairT c V)))

/-- Decode the common parameters once for both the count and incidence versions. -/
def imageRowProgram
    (term : ∀ (_p _f _H _z _n _h _A _μ _b _T _i _j _M _P _D _c _V : PTm 2), PTm 2) : PTm 2 :=
  let x := fstT (var 1)
  let u := fstT x
  let v := fstT (sndT x)
  let w := sndT (sndT x)
  let a := fstT (sndT (var 1))
  let d := sndT (sndT (var 1))
  term (fstT (fstT u)) (sndT (fstT u)) (fstT (sndT u)) (sndT (sndT u))
    (fstT (fstT v)) (sndT (fstT v)) (fstT (sndT v)) (sndT (sndT v))
    (fstT (fstT w)) (sndT (fstT w)) (sndT w) (var 0)
    (fstT a) (sndT a) (fstT d) (fstT (sndT d)) (sndT (sndT d))

def imageActionBody : PTm 2 := imageRowProgram imageActionTerm

def imageAction (p f H z n h A μ b T i M P D c V : PTm k) :=
  residueVectorSumFold imageActionBody M D (succ i)
    (imageActionArgs (imageArgs p f H z n h A μ b T i) M P D c V)

ipra_subst imageActionArgs
ipra_subst imageAction [subst_residueVectorSumFold,subst_imageActionArgs,subst_imageArgs]

theorem imageActionBody_at (p f H z n h A μ b T i j M P D c V : PTm k) :
    Γ ⊢[PRAAx] inst2 imageActionBody j (imageActionArgs (imageArgs p f H z n h A μ b T i) M P D c V) ≐
      imageActionTerm p f H z n h A μ b T i j M P D c V := by
  unfold imageActionArgs imageArgs
  ipra_eval [imageActionBody,imageRowProgram,subst_imageActionTerm]

theorem imageActionRow (p f H z n h A μ b T i M P D c V : PTm k) :
    Γ ⊢[PRAAx] appliesImageAction imageActionBody (imageActionArgs (imageArgs p f H z n h A μ b T i) M P D c V)
      p f H z n h A μ b T i M P D c V := by
  unfold appliesImageAction
  ipra_enter [_hj] using [subst_imageActionArgs,subst_imageArgs]
  exact imageActionBody_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem image_action (n A P D c V : PTm k) (hf : Γ ⊢[PRAAx] valid p f H)
    (hz : Γ ⊢[PRAAx] z ≐ pw p b) (hq : Γ ⊢[PRAAx] pw p f ≐ z*z)
    (hh : Γ ⊢[PRAAx] h ≐ succ T) (cover : Γ ⊢[PRAAx] le (rowExponent b T i) μ)
    (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] imageAction p f H z n h A μ b T i M P D c V ≐
      scalarVector M D (pw p μ)
        (scalarVector M D (sourceImages p f H z n h A i) (residueIter M P D c i V)) :=
  image_action_transfer hf hz hq hh cover hM (imageActionRow p f H z n h A μ b T i M P D c V)

theorem image_action_box (n A P D c V : PTm k) (hf : Γ ⊢[PRAAx] valid p f H)
    (hz : Γ ⊢[PRAAx] z ≐ pw p b) (hq : Γ ⊢[PRAAx] pw p f ≐ z*z)
    (hh : Γ ⊢[PRAAx] h ≐ succ T) (hi : Γ ⊢[PRAAx] le i r)
    (hr : Γ ⊢[PRAAx] le r T) (hb : Γ ⊢[PRAAx] le (two*b) B) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] imageAction p f H z n h A (B*r*T) b T i M P D c V ≐
      scalarVector M D (pw p (B*r*T))
        (scalarVector M D (sourceImages p f H z n h A i) (residueIter M P D c i V)) :=
  image_action n A P D c V hf hz hq hh (rowExponent_le hi hr hb) hM

#print axioms imageActionBody_at
#print axioms imageActionRow
#print axioms image_action
#print axioms image_action_box

end LeanProofs.IPRA.Algebra.FiniteFields
