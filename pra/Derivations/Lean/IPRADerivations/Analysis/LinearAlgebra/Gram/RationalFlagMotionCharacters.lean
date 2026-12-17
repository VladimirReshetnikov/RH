import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFlagIsometry
import IPRADerivations.Core.InductTactics

/-! # Adjacent comparisons from character agreement on common isometries

The scalar tests only use values at field-linear isometries fixing
both prefixes. The hypothesis about the characters remains explicit. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.RationalTailSystem

open_ipra
open RationalBlockAlgebraDeterminant
open RationalCayley (perpendicular subst_perpendicular)
open RationalDivision (subtract subst_subtract)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalStarAlgebraTraceForm
open RationalSupMetric (denominatorOf subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a C G H A B U V W u s j h : PTm n}

def motionCharactersAt (E a H A B u j h : PTm n) :=
  let S := fun X : PTm n => Syn.shift (Syn.shift (Syn.shift X))
  Fm.all (Fm.all (Fm.all
    (jointMotion (S E) (S a) (S H) (S A) (S B) (var 2) (var 1) (var 0) (S u) (S j) (S h) ⟶
      denominatorOf (subtract
        (rootTrace (S A) (var 2) (S u*S h) (S j*S h) (S h))
        (rootTrace (S B) (var 1) (S u*S h) (S j*S h) (S h))) ≐ one)))

def motionCharacters (E a H A B u s h : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    motionCharactersAt (Syn.shift E) (Syn.shift a) (Syn.shift H) (Syn.shift A)
      (Syn.shift B) (Syn.shift u) (var 0) (Syn.shift h))

ipra_subst motionCharactersAt [Syn.shift_subst,Syn.subst_shift,subst_jointMotion,
  subst_denominatorOf,subst_subtract,subst_rootTrace]
ipra_subst motionCharacters [Syn.shift_subst,Syn.subst_shift,subst_motionCharactersAt]

theorem character_of_motion (agree : Γ ⊢[PRAAx] motionCharactersAt E a H A B u j h)
    (move : Γ ⊢[PRAAx] jointMotion E a H A B U V W u j h) :
    Γ ⊢[PRAAx] denominatorOf (subtract
      (rootTrace A U (u*h) (j*h) h) (rootTrace B V (u*h) (j*h) h)) ≐ one := by
  ipra_elims agree at [U,V,W] with [move] using [motionCharactersAt,subst_jointMotion,
    subst_denominatorOf,subst_subtract,subst_rootTrace]

theorem probe_of_motion (field : Γ ⊢[PRAAx] isRatField E a h)
    (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (trace : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (form : Γ ⊢[PRAAx] isBlockHermitian E a C u h G)
    (nz : Γ ⊢[PRAAx] nonzero (determinant G (u*h)))
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u (s+one) h A)
    (hb : Γ ⊢[PRAAx] isBlockAlgMat E a u (s+one) h B)
    (pos : Γ ⊢[PRAAx] lt j s) :
    let H := traceForm (basisTraceGram E C h) G u h
    (Γ ⊢[PRAAx] perpendicular H A A (u*h) (s*h) (s*h+h)) →
    (Γ ⊢[PRAAx] perpendicular H B B (u*h) (s*h) (s*h+h)) →
    (Γ ⊢[PRAAx] motionCharactersAt E a H A B u j h) →
    (Γ ⊢[PRAAx] fieldProbe A B u j h) := by
  intro H pa pb agree
  have bound : Γ ⊢[PRAAx] lt (j+one) (s+one) := by ipra_le! with [pos]
  obtain ⟨both,eq⟩ := probe_shear field ha hb bound
  rw [eq]
  exact character_of_motion agree (motion_of_shear star trace form nz ha pos both pa pb)

theorem probes_of_motions (field : Γ ⊢[PRAAx] isRatField E a h)
    (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (trace : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (form : Γ ⊢[PRAAx] isBlockHermitian E a C u h G)
    (nz : Γ ⊢[PRAAx] nonzero (determinant G (u*h)))
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u (s+one) h A)
    (hb : Γ ⊢[PRAAx] isBlockAlgMat E a u (s+one) h B) :
    let H := traceForm (basisTraceGram E C h) G u h
    (Γ ⊢[PRAAx] perpendicular H A A (u*h) (s*h) (s*h+h)) →
    (Γ ⊢[PRAAx] perpendicular H B B (u*h) (s*h) (s*h+h)) →
    (Γ ⊢[PRAAx] motionCharacters E a H A B u s h) →
    (Γ ⊢[PRAAx] fieldProbes A B u s h) := by
  intro H pa pb agree
  dsimp only [H] at pa pb agree
  unfold fieldProbes
  ipra_enter [pos] with [field,star,trace,form,nz,ha,hb,pa,pb,agree] using [
    subst_motionCharacters,
    subst_isRatField,subst_isStarAlg,subst_nonzero,subst_determinant,subst_basisTraceGram,
    subst_isBlockHermitian,subst_isBlockAlgMat,subst_perpendicular,subst_traceForm]
  refine probe_of_motion field star trace form nz ha hb pos pa pb ?_
  ipra_elim agree at (var 0) with [pos] using [motionCharacters,subst_motionCharactersAt]

#print axioms character_of_motion
#print axioms probe_of_motion
#print axioms probes_of_motions

end LeanProofs.IPRA.Analysis.RationalTailSystem
