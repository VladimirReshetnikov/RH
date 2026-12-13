import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFrobeniusCancel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullIdentityTable
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Existence

/-! A right factor with one direction per column. A zero orientation flag
selects the inverse Frobenius of a source direction. Every other flag
selects the forward Frobenius. Both are decoded as residue vectors. -/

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

def rightWord (p D X t e : PTm n) :=
  let H := firstMonicIrreducibleWord p D
  let x := packResidueVector p D X
  sel (eqb t zero) (frobRoot p D H x e) (conjugate p D H x e)

ipra_subst rightWord [sel,subst_frobRoot,subst_conjugate,subst_firstMonicIrreducibleWord,
  subst_packResidueVector]

def rightEntry (p D X t e : PTm n) :=
  residueWordVector p D (rightWord p D X t e)

ipra_subst rightEntry [residueWordVector,subst_digitRows,subst_rightWord]

private def rightBody : PTm 3 :=
  let z := var 2
  let p := fstT (fstT z)
  let D := sndT (fstT z)
  let V := fstT (sndT z)
  let T := fstT (sndT (sndT z))
  let E := sndT (sndT (sndT z))
  rightEntry p D (cell V (var 0) (var 1)) (entry T (var 1)) (entry E (var 1))

def rightTable (p D V T E m N : PTm n) :=
  table rightBody m N (pairT (pairT p D) (pairT V (pairT T E)))

ipra_subst rightTable

theorem right_at (p D V T E m N k u : PTm n)
    (hk : Γ ⊢[PRAAx] lt k m) (hu : Γ ⊢[PRAAx] lt u N) :
    Γ ⊢[PRAAx] cell (rightTable p D V T E m N) k u ≐
      rightEntry p D (cell V k u) (entry T u) (entry E u) := by
  refine (table_lookup rightBody m N _ k u hk hu).eqTrans ?_
  ipra_eval [rightBody,subst_rightEntry]

theorem right_word_lt (p D X t e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] lt (rightWord p D X t e) (pw p D) := by
  have h := WordField.first_valid hp hD
  dsimp only [rightWord]
  ipra_cases (eq_or_ne t zero) as [s,r] with [h]
  · exact lt_congr (sel_one (eqb_of_eq s)).eqSymm (.eqRefl _) (frob_root_lt h _ _)
  exact lt_congr (sel_zero (eqb_of_ne r)).eqSymm (.eqRefl _) (frob_lt h _ _)

theorem source_word (p D X t e : PTm n) (src : Γ ⊢[PRAAx] t ≐ zero) :
    Γ ⊢[PRAAx] rightWord p D X t e ≐
      frobRoot p D (firstMonicIrreducibleWord p D) (packResidueVector p D X) e :=
  sel_one (eqb_of_eq src)

theorem partner_word (p D X t e : PTm n) (dst : Γ ⊢[PRAAx] neg (t ≐ zero)) :
    Γ ⊢[PRAAx] rightWord p D X t e ≐
      conjugate p D (firstMonicIrreducibleWord p D) (packResidueVector p D X) e :=
  sel_zero (eqb_of_ne dst)

#print axioms right_at
#print axioms right_word_lt
#print axioms source_word
#print axioms partner_word

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
