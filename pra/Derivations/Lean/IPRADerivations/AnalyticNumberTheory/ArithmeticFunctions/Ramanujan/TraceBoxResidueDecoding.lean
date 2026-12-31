import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxResidueMatrix
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.QuadraticClassPacking

/-! # Recovering the residue word from a translated frame

Every prime reads the same matrix, so patching gives its residues
modulo the full modulus. The bound on the word is only needed when
packing those residues back into the original word. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftQ liftZ)
open LeanProofs.IPRA.Analysis.CyclotomicFrame (frameArgs diagonalArgs)
open LeanProofs.IPRA.QBody
  (rectMod patch residueMatrix residueArgs subst_residueArgs congr_patch congr_symm
    congr_of_eq localWord pack_residues_eq pack_residue_matrix)
open ModularArithmetic.PrimePowerCRT (part_positive)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem patch_reader (word : PTm 2) (T P U V a K b c M : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] rectMod (patch (residueReader word)) residueMatrix K M (phi P)
      (pairT K (translatedFrame T P U V a K (pairT b c)))
      (residueArgs K (phi P) (inst2 word b c)) := by
  unfold rectMod
  ipra_enter [_hs,_hh] with [hk] using
    [translatedFrame,frameArgs,diagonalArgs,subst_pairT,subst_residueArgs,phi,subst_ap2,subst_inst2]
  refine congr_symm (congr_patch (residueReader word) _ _ _ _ _ hk ?_)
  ipra_enter [_hl,hp] using
    [liftQ,liftZ,QBody.cell,QBody.val,ZB.subst_val,subst_pairT,subst_residueArgs,phi,subst_ap2,subst_inst2]
  exact congr_symm (congr_of_eq (part_positive _ _ hp) (residue_reader word _ _ _ _ _ _ _ _ _ _ _))

theorem read_local_word (word : PTm 2) (T P U V a K b c M : PTm n)
    (hk : Γ ⊢[PRAAx] le one K)
    (hw : Γ ⊢[PRAAx] lt (inst2 word b c) (pw K (M*phi P+M*phi P))) :
    Γ ⊢[PRAAx] localWord (residueReader word) K M (phi P)
      (translatedFrame T P U V a K (pairT b c)) ≐ inst2 word b c :=
  (pack_residues_eq _ _ _ _ _ _ _ hk (patch_reader word T P U V a K b c M hk)).eqTrans
    (pack_residue_matrix K M (phi P) (inst2 word b c) hk hw)

#print axioms patch_reader
#print axioms read_local_word

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
