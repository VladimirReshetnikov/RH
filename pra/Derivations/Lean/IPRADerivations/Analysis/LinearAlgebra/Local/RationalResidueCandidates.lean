import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelResidues
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalResidueMultiples
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectEnumeration

/-! # Searching the multiples of one residue

At address i, decode U and test whether ZU is nonzero modulo p.
The score is the index of the multiplication kernel on the order. -/

set_option autoImplicit false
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

section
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

end

variable (E d p Z : PTm 1)

private def liftParam (u : PTm 1) : PTm 2 := inst1 u (var 1)

def residueScore : PTm 2 :=
  kernelDegree (liftParam E) (identityMat (liftParam d)) (liftParam d)
    (residueCandidate (liftParam E) (liftParam d) (liftParam p) (liftParam Z) (var 0)) (liftParam p)

def residueActive : PTm 2 :=
  residueFlag (residueCandidate (liftParam E) (liftParam d) (liftParam p) (liftParam Z) (var 0))
    (liftParam d) (liftParam p)

theorem residueScore_at (i : PTm 1) :
    inst2 (residueScore E d p Z) i (var 0) =
      kernelDegree E (identityMat d) d (residueCandidate E d p Z i) p := by
  simp only [inst2,residueScore,liftParam,subst_kernelDegree,subst_identityMat,subst_residueCandidate,
    subst_inst1,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero,inst1_var]

theorem residueActive_at (i : PTm 1) :
    inst2 (residueActive E d p Z) i (var 0) = residueFlag (residueCandidate E d p Z i) d p := by
  simp only [inst2,residueActive,liftParam,subst_residueFlag,subst_residueCandidate,
    subst_inst1,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero,inst1_var]

#print axioms subst_residueCandidate
#print axioms subst_residueFlag
#print axioms residueFlag_iff
#print axioms residueScore_at
#print axioms residueActive_at

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
