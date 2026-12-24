import IPRADerivations.Analysis.LinearAlgebra.Local.RationalResidueTrial
import IPRADerivations.Foundations.AdmissibleMinimum

/-! # A nonzero multiple of minimum kernel index

The algebra unit supplies the initial address. Each integral multiple
has a representative among the trials, including when the dimension
or modulus is nonstandard. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBorderScale (border)
open RationalCosetCode (latticeMem)
open RationalIntegralBlocks (integerRect)
open RationalLatticeBox (readRect_integer rectKey rectKey_lt)
open RationalMatrixAlgebra (identityMat)
open RationalStarAlgebraTraceForm (algMul)

open LeanProofs.IPRA.Foundations.AdmissibleMinimum (choose choose_spec choose_minimal)

variable {Γ : List (Fm PTm 1)} {E e d D Z p T U : PTm 1}

def residueIndex (E e d p Z : PTm 1) :=
  choose (residueScore E d p Z) (residueActive E d p Z) (rectKey e d one p)
    (pw (pw p one) d) (var 0)

def residueMinimum (E e d p Z : PTm 1) :=
  residueCandidate E d p Z (residueIndex E e d p Z)

theorem residue_minimum (ord : Γ ⊢[PRAAx] orderData E e d D)
    (hp : Γ ⊢[PRAAx] le one p) (iz : Γ ⊢[PRAAx] integerRect Z d one)
    (nz : Γ ⊢[PRAAx] neg (latticeMem (border p d) d Z)) :
    let R := residueMinimum E e d p Z
    Γ ⊢[PRAAx] integerRect R d one ⋏ neg (latticeMem (border p d) d R) := by
  intro R
  have start := residue_trial ord hp iz ord.andE₂.andE₂.andE₁ iz (unit_multiple_key ord hp iz) nz
  have ok := (choose_spec (residueScore E d p Z) (residueActive E d p Z)
    (rectKey_lt e d one hp) start.andE₁).andE₂
  rw [residueActive_at] at ok
  have ir : Γ ⊢[PRAAx] integerRect R d one :=
    integer_product ord.andE₂.andE₁ iz (readRect_integer _ _ _ _)
  exact .andI ir ((residueFlag_iff ord.andE₂.andE₂.andE₂.andE₂ hp ir).iffMp ok)

theorem residue_minimal (ord : Γ ⊢[PRAAx] orderData E e d D)
    (hp : Γ ⊢[PRAAx] le one p) (iz : Γ ⊢[PRAAx] integerRect Z d one)
    (nz : Γ ⊢[PRAAx] neg (latticeMem (border p d) d Z))
    (iu : Γ ⊢[PRAAx] integerRect U d one) (it : Γ ⊢[PRAAx] integerRect T d one)
    (key : Γ ⊢[PRAAx] rectKey T d one p ≐ rectKey (algMul E d Z U) d one p)
    (off : Γ ⊢[PRAAx] neg (latticeMem (border p d) d T)) :
    Γ ⊢[PRAAx] le (kernelDegree E (identityMat d) d (residueMinimum E e d p Z) p)
      (kernelDegree E (identityMat d) d T p) := by
  have start := residue_trial ord hp iz ord.andE₂.andE₂.andE₁ iz (unit_multiple_key ord hp iz) nz
  have test := residue_trial ord hp iz iu it key off
  have bound := choose_minimal (residueScore E d p Z) (residueActive E d p Z)
    (rectKey_lt e d one hp) start.andE₁ (rectKey_lt U d one hp) test.andE₁
  have claim := le_congr (.eqRefl _) test.andE₂ bound
  rw [residueScore_at] at claim
  exact claim

#print axioms residue_minimum
#print axioms residue_minimal

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
