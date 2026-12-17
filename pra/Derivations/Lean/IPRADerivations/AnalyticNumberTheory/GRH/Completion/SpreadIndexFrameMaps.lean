import IPRADerivations.Analysis.Polynomials.Products.RationalSelectionTable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisMeasurement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexFixedPair

/-! # Maps for the selected part of each twisted frame

The coordinate tables use the same selection B on both sides, before
choosing a prime. Test the two full polynomial responses on the local
target basis. Its integral recovery map then computes the maps needed
for the measured columns RB. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRowIndependence (transpose)
open Primes (prime)
open RationalGraphColumns (response onFrame readMaps sliceMaps measured_slices)
open RationalMatrixAlgebra (matMul)
open RationalPolynomialMatrix (product_response transpose_response selection selection_values
  selection_transpose)
open SpreadColumnBasis (Measurement)
open TerminalCorrectedGram (Data)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {U : PTm 2} {g : Measurement n} {p q R L m N y B h k l d : PTm n}

/-- A polynomial matrix in frame coordinates, before selection. -/
def inFrame (p q T D F h l m d : PTm n) :=
  onFrame p q (product T D d h l m) F h m (d+d)

def coefficientMaps (g : Measurement n) (p T D h l m L d : PTm n) :=
  readMaps (product T D d h l m) (g.frame p) g.back h m L (d+d)

theorem measured_response {T D A : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (target : Γ ⊢[PRAAx] g.checks U p R L m N y)
    (act : Γ ⊢[PRAAx] response A (product T D d h l m) B h m k (d+d))
    (weight : Γ ⊢[PRAAx] inFrame p q T D (g.frame p) h l m d) :
    Γ ⊢[PRAAx] sliceMaps p q A (coefficientMaps g p T D h l m L d) (matMul R B L m k) h L k (d+d) := by
  have full := (g.measured_frame hp target).andE₁
  unfold Measurement.checks at target
  ipra_rcases target as ⟨_,_,_,_,_,_,_,_,back,_,int⟩
  exact measured_slices hp full back int act weight

theorem measured_left (T D Y B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k l)
    (target : Γ ⊢[PRAAx] g.checks U p R L m N y)
    (weight : Γ ⊢[PRAAx] inFrame p q T D (g.frame p) h l m d) :
    let C := transpose (selection D B Y l m k d) l l
    Γ ⊢[PRAAx] sliceMaps p q (left T C d h l) (coefficientMaps g p T D h l m L d)
      (matMul R B L m k) h L k (d+d) :=
  measured_response hp target (transpose_response T h hk (selection_transpose D B Y m d hk)) weight

theorem measured_right (T D Y B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k l)
    (target : Γ ⊢[PRAAx] g.checks U p R L m N y)
    (weight : Γ ⊢[PRAAx] inFrame p q T D (g.frame p) h l m d) :
    Γ ⊢[PRAAx] sliceMaps p q (right T (selection D B Y l m k d) d h l)
      (coefficientMaps g p T D h l m L d) (matMul R B L m k) h L k (d+d) :=
  measured_response hp target (product_response T h hk (selection_values D B Y l m k d)) weight

theorem measured_columns (a : Data n) (T V D E Y Z B X X' : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k a.columnCount)
    (target : Γ ⊢[PRAAx] g.checks U p R L m N y)
    (modulus : Γ ⊢[PRAAx] TerminalLocalCoefficient.coefficients p a.modulus a.degree)
    (wl : Γ ⊢[PRAAx] inFrame p q T D (g.frame p) a.rowCount a.columnCount m d)
    (wr : Γ ⊢[PRAAx] inFrame p q V E (g.frame p) a.rowCount a.columnCount m d) :
    let h := a.rowCount
    let l := a.columnCount
    let C := left T (transpose (selection D B Y l m k d) l l) d h l
    let C' := right V (selection E B Z l m k d) d h l
    (Γ ⊢[PRAAx] auxiliary p C X h k l (d+d)) →
    (Γ ⊢[PRAAx] auxiliary p C' X' h k l (d+d)) →
    (Γ ⊢[PRAAx] columnTests a p q (matMul R B L m k) L k (d+d) C C' X X'
      (coefficientMaps g p T D h l m L d) (coefficientMaps g p V E h l m L d)) := by
  intro h l C C' aux aux'
  exact .andI modulus (.andI (measured_left T D Y B hp hk target wl)
    (.andI (measured_right V E Z B hp hk target wr) (.andI aux aux')))

#print axioms measured_left
#print axioms measured_right
#print axioms measured_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
