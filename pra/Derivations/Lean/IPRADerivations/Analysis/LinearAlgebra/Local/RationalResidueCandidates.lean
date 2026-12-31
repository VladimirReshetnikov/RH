import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelResidues
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalResidueMultiples
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectEnumeration

/-! # Searching the multiples of one residue

At address i, decode U and test whether ZU is nonzero modulo p.
The score is the index of the multiplication kernel on the order. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalBorderScale (border)
open RationalCosetCode (latticeMem)
open RationalIntegralBlocks (integerRect)
open RationalLatticeBox (readRect rectKey)
open RationalMatrixAlgebra (identityMat)
open RationalStarAlgebraTraceForm (algMul)
open RationalLatticeBox (subst_readRect subst_rectKey)
open RationalMatrixAlgebra (subst_identityMat)
open RationalStarAlgebraTraceForm (subst_algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D Z p T : PTm n}

def residueCandidate (E d p Z i : PTm n) := algMul E d Z (readRect p d one i)

ipra_subst residueCandidate [subst_algMul,subst_readRect]

def residueFlag (T d p : PTm n) :=
  monus one (eqb (rectKey T d one p) (rectKey (zeroMat d one) d one p))

ipra_subst residueFlag [subst_eqb,subst_rectKey,subst_zeroMat]

theorem residueFlag_iff (hd : Γ ⊢[PRAAx] le one d) (hp : Γ ⊢[PRAAx] le one p)
    (it : Γ ⊢[PRAAx] integerRect T d one) :
    Γ ⊢[PRAAx] Fm.iff (neg (residueFlag T d p ≐ zero)) (neg (latticeMem (border p d) d T)) := by
  have h := border_iff_key_zero hd hp it
  exact .iffI (.impI (.impI (Prf.hyp0.wk.impE (Common.eqb_compl_zero_of_eq
      (h.wk.wk.iffMp Prf.hyp0)))))
    (.impI (.impI (Prf.hyp0.wk.impE (h.wk.wk.iffMpr (Common.eq_of_eqb_compl_zero Prf.hyp0)))))

/-- The search bodies are fixed. All order and residue data travel in one parameter. -/
def residueArgs (E d p Z : PTm n) := pairT E (pairT d (pairT p Z))

ipra_subst residueArgs [subst_pairT]

private def residueTrialBody : PTm 2 :=
  let u := sndT (var 1)
  let v := sndT u
  residueCandidate (fstT (var 1)) (fstT u) (fstT v) (sndT v) (var 0)

def residueScore : PTm 2 :=
  let u := sndT (var 1)
  kernelDegree (fstT (var 1)) (identityMat (fstT u)) (fstT u) residueTrialBody (fstT (sndT u))

def residueActive : PTm 2 :=
  let u := sndT (var 1)
  residueFlag residueTrialBody (fstT u) (fstT (sndT u))

theorem residueScore_at (E d p Z i : PTm n) :
    Γ ⊢[PRAAx] inst2 residueScore i (residueArgs E d p Z) ≐
      kernelDegree E (identityMat d) d (residueCandidate E d p Z i) p := by
  ipra_eval! [residueScore,residueTrialBody,residueArgs,subst_kernelDegree,subst_identityMat,subst_residueCandidate]

theorem residueActive_at (E d p Z i : PTm n) :
    Γ ⊢[PRAAx] inst2 residueActive i (residueArgs E d p Z) ≐
      residueFlag (residueCandidate E d p Z i) d p := by
  ipra_eval! [residueActive,residueTrialBody,residueArgs,subst_residueFlag,subst_residueCandidate]

#print axioms subst_residueArgs
#print axioms subst_residueCandidate
#print axioms subst_residueFlag
#print axioms residueFlag_iff
#print axioms residueScore_at
#print axioms residueActive_at

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
