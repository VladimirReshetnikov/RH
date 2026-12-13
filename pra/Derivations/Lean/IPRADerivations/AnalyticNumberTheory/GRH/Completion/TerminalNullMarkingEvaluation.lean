import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMarkingCoefficient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMarkedFamily

/-! Transport the coefficient identity through evaluation, including
all the unused coordinates between the powers of the Kronecker generator. -/

set_option autoImplicit false
set_option maxHeartbeats 2250000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open Primes (prime)
open TerminalFillingPolynomialRows (degree_le_common_left)
open TerminalFillingDiagramRows (diagramPolynomials)
open TerminalFillingDiagramGrid (increasingPolynomials)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open GaussianPolynomialDeterminantTerms (cell subst_cell)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def combinedRow (q A B C N L i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    rem (integerLift (Syn.shift q) (cell (Syn.shift C) (Syn.shift i) (var 0))) (Syn.shift q) ≐
    rem (comboCoefficient (Syn.shift q) (Syn.shift A) (Syn.shift B) (Syn.shift N) (var 0))
      (Syn.shift q))
ipra_subst combinedRow [Syn.subst_shift,Syn.shift_subst]

theorem combined_at (q A B C N L i j : PTm n) (eq : Γ ⊢[PRAAx] combinedRow q A B C N L i)
    (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] rem (integerLift q (cell C i j)) q ≐ rem (comboCoefficient q A B N j) q := by
  ipra_elim eq at j with [hj] using [combinedRow,subst_cell,subst_integerLift,subst_comboCoefficient]

theorem row_of_combination (p F S H J b v A B C N L R i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hb : Γ ⊢[PRAAx] le one b)
    (hl : Γ ⊢[PRAAx] le L (pw b v)) (fit : Γ ⊢[PRAAx] le (pw p J*L) F)
    (eq : Γ ⊢[PRAAx] combinedRow (pw p (succ H)) A B C N L i) :
    Γ ⊢[PRAAx] evaluateRow p F S H J b v C R L i ≐ evaluateRows p F S H J b v A B N L := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [atF] with [hp,hb,hl,fit,eq] using [Fermat.subst_prime,subst_evaluateRows,
    subst_evaluateRow,subst_combinedRow]
  ipra_scope l sh Δ shifting [p,F,S,H,J,b,v,A,B,C,N,L,R,i]
  ipra_by_cases slot : coefficientSlot (pw p' J') L' l with *
  · refine (evaluate_row_inside p' F' S' H' J' b' v' C' R' L' hp hb hl fit i' l slot).eqTrans
      (Prf.eqTrans ?_ (evaluate_rows_inside p' F' S' H' J' b' v' B' N' L' hp hb hl fit A' l slot).eqSymm)
    exact combined_at _ _ _ _ _ _ _ _ eq slot.andE₂
  · exact (evaluate_row_outside p' F' S' H' J' b' v' C' R' L' hp hb hl fit i' l atF slot).eqTrans
      (evaluate_rows_outside p' F' S' H' J' b' v' B' N' L' hp hb hl fit A' l atF slot).eqSymm

#print axioms combined_at
#print axioms row_of_combination

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
