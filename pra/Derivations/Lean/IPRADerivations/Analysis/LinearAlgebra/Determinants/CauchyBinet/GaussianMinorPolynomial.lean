import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.GaussianInitialWord
import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.RowCauchyBinet
import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianMonomialSum

/-! # Polynomial of displaced minors

For each increasing selection, add the product of the corresponding
minors at its displacement. All other words have coefficient zero.
The width is independent of the number of words. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianMinorProjection

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open PrimeRemainderLocalPolynomialFold (valueBody sumValues)
open TerminalRowIncreasing (increasingWordBit increasing_word_bit_reflection)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open TerminalRowCauchyBinet (groupedBody grouped_body_skipped grouped_body_kept)
open TerminalRowMinor (rowMinor)
open GaussianRationalMatrixFiniteSums (scalarFields subst_scalarFields scalar_fields_at)
open GaussianScalarRectangularDeterminant (orderedData selectedColumns)
open GaussianScalarDeterminant (scalarDet)
open GaussianRationalHorner (evaluate qmul qzero)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalReciprocal (power powerF)

variable {n : ℕ} {Γ : List (Fm PTm n)} {b N s : PTm n}

def degree (b N : PTm n) := N * monus b N
def exponent (b N s : PTm n) := displacement (digitRows b N s) N
ipra_subst degree
ipra_subst exponent

def exponentBody : PTm 2 :=
  exponent (scalarFields (var 1) 3) (scalarFields (var 1) 2) (var 0)

theorem exponent_at (A B b N s : PTm n) :
    Γ ⊢[PRAAx] inst2 exponentBody s (orderedData A B b N) ≐ exponent b N s := by
  simp only [inst2,exponentBody,subst_exponent,subst_scalarFields,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,orderedData]
  ipra_congr (exponent (var 0) (var 1) (var 2) : PTm 3)
    with [scalar_fields_at A B N b 3,scalar_fields_at A B N b 2,.eqRefl s]

def rows (A B b N : PTm n) :=
  GaussianMonomialSum.rows groupedBody exponentBody (degree b N) (pw b N) (orderedData A B b N)

def polynomial (A B b N : PTm n) :=
  GaussianMonomialSum.polynomial groupedBody exponentBody (degree b N) (pw b N) (orderedData A B b N)

ipra_subst rows
ipra_subst polynomial

theorem polynomial_length (A B b N : PTm n) :
    Γ ⊢[PRAAx] length (polynomial A B b N) ≐ succ (degree b N) :=
  GaussianMonomialSum.polynomial_length _ _ _ _ _

theorem polynomial_evaluation (A B b N z : PTm n) :
    Γ ⊢[PRAAx] evaluate (polynomial A B b N) z ≐ sumValues (rows A B b N) (pw b N) z :=
  GaussianMonomialSum.polynomial_evaluation _ _ _ _ _ _

theorem skipped (A B z : PTm n) (hs : Γ ⊢[PRAAx] lt s (pw b N))
    (off : Γ ⊢[PRAAx] increasingWordBit b N s ≐ zero) :
    Γ ⊢[PRAAx] inst2 valueBody s (pairT (rows A B b N) z) ≐ qzero :=
  GaussianMonomialSum.value_zero groupedBody exponentBody _ _ _ _ _ hs
    (grouped_body_skipped A B b N s off)

theorem kept (A B z : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hs : Γ ⊢[PRAAx] lt s (pw b N)) (on : Γ ⊢[PRAAx] increasingWordBit b N s ≐ one) :
    Γ ⊢[PRAAx] inst2 valueBody s (pairT (rows A B b N) z) ≐
      qmul (qmul (scalarDet (selectedColumns A b N s) N) (scalarDet (rowMinor B (digitRows b N s) N) N))
        (power z (exponent b N s)) := by
  have exp := exponent_at (Γ := Γ) A B b N s
  have bound := displacement_le hb ((increasing_word_bit_reflection b N s).iffMp on)
  exact (GaussianMonomialSum.value_bounded groupedBody exponentBody (degree b N) _ _ z _ hs
    (le_congr exp.eqSymm (.eqRefl _) bound)).eqTrans
      (qmul_congr (grouped_body_kept A B b N s on) (congrAp2 powerF exp (.eqRefl z)))

#print axioms exponent_at
#print axioms polynomial_length
#print axioms polynomial_evaluation
#print axioms skipped
#print axioms kept

end LeanProofs.IPRA.Analysis.GaussianMinorProjection
