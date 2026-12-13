import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFrobeniusRead

/-! Assemble each raw direction from row zero of its own opposite table.
The same list can contain different opposite tables at different slots.
Only the requested row is read, at the same coordinate k. -/

set_option autoImplicit false
set_option maxHeartbeats 1540000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table table_lookup)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector pack_residue_vector_lt)
open HeckeColengthSelectedDeterminant (residueWordVector residue_word_vector_at)
open TerminalRowMultiplicity (subst_digitRows)
open WordField (conjugate subst_conjugate)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def oppositeBody : PTm 3 := cell (entry (var 2) (var 1)) zero (var 0)

def opposites (Ys m N : PTm n) := table oppositeBody m N Ys

ipra_subst opposites

theorem opposite_at (Ys m N k u : PTm n)
    (hk : Γ ⊢[PRAAx] lt k m) (hu : Γ ⊢[PRAAx] lt u N) :
    Γ ⊢[PRAAx] cell (opposites Ys m N) k u ≐ cell (entry Ys u) zero k := by
  refine (table_lookup oppositeBody m N Ys k u hk hu).eqTrans ?_
  ipra_eval [oppositeBody]

theorem opposite_cell (Ys m N k u W : PTm n)
    (hk : Γ ⊢[PRAAx] lt k m) (hu : Γ ⊢[PRAAx] lt u N)
    (same : Γ ⊢[PRAAx] entry Ys u ≐ W) :
    Γ ⊢[PRAAx] cell (opposites Ys m N) k u ≐ cell W zero k := by
  ipra_rw [opposite_at Ys m N k u hk hu,same]

variable (p D V Ys T E m N k u W : PTm n)
  (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
  (hk : Γ ⊢[PRAAx] lt k m) (hu : Γ ⊢[PRAAx] lt u N)

include hp hD hk hu

theorem source_opposite (src : Γ ⊢[PRAAx] entry T u ≐ zero)
    (same : Γ ⊢[PRAAx] cell V k u ≐ cell W zero k) :
    Γ ⊢[PRAAx] packResidueVector p D (cell (rightTable p D V T E m N) k u) ≐
      frobRoot p D (firstMonicIrreducibleWord p D)
        (packResidueVector p D (cell W zero k)) (entry E u) := by
  ipra_rw [source_right p D V T E m N k u hp hD hk hu src,same]
    using [subst_frobRoot,subst_packResidueVector]

theorem partner_opposite (dst : Γ ⊢[PRAAx] neg (entry T u ≐ zero))
    (same : Γ ⊢[PRAAx] cell V k u ≐ cell W zero k) :
    Γ ⊢[PRAAx] packResidueVector p D (cell (rightTable p D V T E m N) k u) ≐
      conjugate p D (firstMonicIrreducibleWord p D)
        (packResidueVector p D (cell W zero k)) (entry E u) := by
  ipra_rw [partner_right p D V T E m N k u hp hD hk hu dst,same]
    using [subst_conjugate,subst_packResidueVector]

theorem source_opposites (src : Γ ⊢[PRAAx] entry T u ≐ zero)
    (same : Γ ⊢[PRAAx] entry Ys u ≐ W) :
    Γ ⊢[PRAAx] packResidueVector p D (cell (rightTable p D (opposites Ys m N) T E m N) k u) ≐
      frobRoot p D (firstMonicIrreducibleWord p D)
        (packResidueVector p D (cell W zero k)) (entry E u) :=
  source_opposite p D _ T E m N k u W hp hD hk hu src (opposite_cell Ys m N k u W hk hu same)

theorem partner_opposites (dst : Γ ⊢[PRAAx] neg (entry T u ≐ zero))
    (same : Γ ⊢[PRAAx] entry Ys u ≐ W) :
    Γ ⊢[PRAAx] packResidueVector p D (cell (rightTable p D (opposites Ys m N) T E m N) k u) ≐
      conjugate p D (firstMonicIrreducibleWord p D)
        (packResidueVector p D (cell W zero k)) (entry E u) :=
  partner_opposite p D _ T E m N k u W hp hD hk hu dst (opposite_cell Ys m N k u W hk hu same)

#print axioms opposite_at
#print axioms opposite_cell
#print axioms source_opposite
#print axioms partner_opposite
#print axioms source_opposites
#print axioms partner_opposites

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
