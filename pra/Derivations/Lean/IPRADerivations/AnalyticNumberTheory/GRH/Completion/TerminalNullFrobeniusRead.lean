import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFrobeniusTable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPackDecode

/-! Read every packed column of the right factor. The input residue
vectors may be arbitrary. Every output coordinate is already reduced. -/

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

variable (p D V T E m N k u : PTm n)
  (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
  (hk : Γ ⊢[PRAAx] lt k m) (hu : Γ ⊢[PRAAx] lt u N)

include hk hu

theorem right_coordinate (l : PTm n) (hl : Γ ⊢[PRAAx] lt l D) :
    Γ ⊢[PRAAx] entry (cell (rightTable p D V T E m N) k u) l ≐
      coef p (rightWord p D (cell V k u) (entry T u) (entry E u)) l := by
  ipra_rw [right_at p D V T E m N k u hk hu]
  exact residue_word_vector_at _ _ _ _ hl

include hp

theorem right_reduced (l : PTm n) (hl : Γ ⊢[PRAAx] lt l D) :
    Γ ⊢[PRAAx] lt (entry (cell (rightTable p D V T E m N) k u) l) p :=
  lt_congr (right_coordinate p D V T E m N k u hk hu l hl).eqSymm (.eqRefl _)
    (coef_lt _ _ _ (le_trans Common.one_le_two hp.andE₁))

include hD

theorem right_read :
    Γ ⊢[PRAAx] packResidueVector p D (cell (rightTable p D V T E m N) k u) ≐
      rightWord p D (cell V k u) (entry T u) (entry E u) := by
  ipra_rw [right_at p D V T E m N k u hk hu] using [subst_packResidueVector]
  exact pack_decode _ _ _ hp (right_word_lt _ _ _ _ _ hp hD)

theorem source_right (src : Γ ⊢[PRAAx] entry T u ≐ zero) :
    Γ ⊢[PRAAx] packResidueVector p D (cell (rightTable p D V T E m N) k u) ≐
      frobRoot p D (firstMonicIrreducibleWord p D)
        (packResidueVector p D (cell V k u)) (entry E u) :=
  (right_read p D V T E m N k u hp hD hk hu).eqTrans (source_word _ _ _ _ _ src)

theorem partner_right (dst : Γ ⊢[PRAAx] neg (entry T u ≐ zero)) :
    Γ ⊢[PRAAx] packResidueVector p D (cell (rightTable p D V T E m N) k u) ≐
      conjugate p D (firstMonicIrreducibleWord p D)
        (packResidueVector p D (cell V k u)) (entry E u) :=
  (right_read p D V T E m N k u hp hD hk hu).eqTrans (partner_word _ _ _ _ _ dst)

#print axioms right_coordinate
#print axioms right_reduced
#print axioms right_read
#print axioms source_right
#print axioms partner_right

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
