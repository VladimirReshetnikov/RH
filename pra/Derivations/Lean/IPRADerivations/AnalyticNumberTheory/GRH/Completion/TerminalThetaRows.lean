import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalThetaMetric
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalThetaProjection

/-! An explicit polynomial table for the projected theta family, with
the rational filling map applied on each class block. The observation
uses the very same projected coordinates as the source short-norm test. -/

set_option autoImplicit false
set_option maxHeartbeats 380000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalThetaRows

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianScalarColumnSelection (cell_congr)
open RationalRowSpanGaussianEmbedding (matrix)
open TerminalCrossPolynomial (value)
open TerminalSourceProjectedCoordinates (projectedCoordinates)
open TerminalSourceShortNorm (stackedRows stacked_row_at classRows)
open TerminalThetaMetric (linear linear_evaluation)
open TerminalThetaProjection (classTable sample projected)
open TerminalThetaPolynomial (degree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coeff (F P d b N k G X p r j : PTm n) :=
  linear F (classTable P d N k G X p) (degree d) b N r j

def data (F P d b N k G X : PTm n) :=
  pairT (pairT (pairT F P) (pairT d b)) (pairT (pairT N k) (pairT G X))

def body : PTm 3 :=
  let a := fstT (var 2)
  let s := sndT (var 2)
  let b := sndT (sndT a)
  coeff (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) b
    (fstT (fstT s)) (sndT (fstT s)) (fstT (sndT s)) (sndT (sndT s))
    (quo (var 0) b) (rem (var 0) b) (var 1)

def polynomials (F P d c b N k G X : PTm n) :=
  table body (b*c) k (data F P d b N k G X)

def width (d : PTm n) := degree d + degree d

def classes (P d c N k G X z : PTm n) :=
  projectedCoordinates (sample P d c N k G X z) c N k G

def observed (F P d c b N k G X z : PTm n) :=
  stackedRows (matrix F b N) (classes P d c N k G X z) c b N k

ipra_subst coeff
ipra_subst data
ipra_subst polynomials
ipra_subst width
ipra_subst classes
ipra_subst observed

theorem at_class (F P d c b N k G X z p r j : PTm n)
    (hp : Γ ⊢[PRAAx] lt p c) (hr : Γ ⊢[PRAAx] lt r b) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] value (coeff F P d b N k G X p r j) (width d) z ≐
      cell (classRows (matrix F b N) (classes P d c N k G X z) b N k p) r j := by
  refine Prf.eqTrans ?_ (right_map_cell _ _ b N k r j hr hj).eqSymm
  refine linear_evaluation _ _ _ _ _ _ _ _ _ hr ?_
  ipra_enter [hi] with [hp,hj]
  exact projected _ _ _ _ _ _ _ _ _ _ _ hp hi hj

theorem polynomials_at (F P d c b N k G X i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (b*c)) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (polynomials F P d c b N k G X) i j ≐
      coeff F P d b N k G X (quo i b) (rem i b) j := by
  refine (table_lookup body (b*c) k (data F P d b N k G X) i j hi hj).eqTrans ?_
  ipra_eval [body,data]

theorem at_row (F P d c b N k G X z i j : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hi : Γ ⊢[PRAAx] lt i (b*c)) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] value (cell (polynomials F P d c b N k G X) i j) (width d) z ≐
      cell (observed F P d c b N k G X z) i j := by
  have e := polynomials_at F P d c b N k G X i j hi hj
  have pos := Common.pos_of_one_le hb
  have qr := div_mod_at (x := i) pos
  have hp := Division.quo_lt_of_lt_mul pos hi
  refine (TerminalCrossPolynomial.congr e).eqTrans
    ((at_class F P d c b N k G X z _ _ j hp qr.andE₂ hj).eqTrans ?_)
  exact ((cell_congr (.eqRefl _) qr.andE₁ (.eqRefl j)).eqTrans
    (stacked_row_at _ _ c b N k _ _ j hb hp qr.andE₂ hj)).eqSymm

theorem at_stack (left : Bool) (F P d c b N k G X z i j : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hi : Γ ⊢[PRAAx] lt i (b*c)) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (TerminalCrossStack.stack left (polynomials F P d c b N k G X)
      (width d) (b*c) k z) i j ≐ TerminalCrossStack.adjust left (cell (observed F P d c b N k G X z) i j) := by
  refine (TerminalCrossStack.at_stack left _ _ _ _ _ _ _ hi hj).eqTrans ?_
  have e := at_row F P d c b N k G X z i j hb hi hj
  cases left
  · exact e
  · exact GaussianRationalConjugation.point_congr e

#print axioms polynomials_at
#print axioms at_row
#print axioms at_stack

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalThetaRows
