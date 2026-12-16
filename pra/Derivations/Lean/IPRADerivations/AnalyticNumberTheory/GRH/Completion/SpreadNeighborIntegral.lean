import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborCongruence
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianPullback
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborCancellation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSignedScalar

/-! The integral image of a marked lattice in its split coordinates.

The matrix F has the common denominator p cleared. Thus F is integral,
a mark of norm p² maps to p² times the distinguished unit, and the
image lattice is the preimage of the local submodules modulo p².
The inverse G reads integral coordinates on that preimage. If the
packed reverse rows agree, the transition G'·F is integral too.

Only the reverse row depends on the oriented chart x. The local
readers of an integral column use a common datum y containing the
target class and the parameters of the family. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborIntegral

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianTranslatedNonconstant (recode)
open SourceCoefficientReductionSignedScalar (signed)
open SpreadNeighborCongruence (Split accepts subst_accepts code subst_code transfer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The signed integer reading on canonical Gaussian scalar codes. -/
def integer (q : PTm n) :=
  let a := fstT (fstT (recode q))
  recode q ≐ signed (fstT a) (sndT a)

def integralRow (X N i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ integer (cell (Syn.shift X) (Syn.shift i) (var 0)))

def integral (X N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ integralRow (Syn.shift X) (Syn.shift N) (var 0))

def column (X y k : PTm n) := pairT k (pairT X y)

def lattice (D : Split) (p i f N x y X : PTm n) :=
  integral X N ⋏ Fm.all (lt (var 0) (Syn.shift N) ⟶
    accepts D (Syn.shift p) (Syn.shift i) (Syn.shift f) (Syn.shift x)
      (column (Syn.shift X) (Syn.shift y) (var 0)))

def coordinates (D : Split) (p i f N x y G : PTm n) :=
  Fm.all (lattice D (Syn.shift p) (Syn.shift i) (Syn.shift f) (Syn.shift N)
    (Syn.shift x) (Syn.shift y) (var 0) ⟶
    integral (rightMap (Syn.shift G) (var 0) (Syn.shift N) (Syn.shift N) (Syn.shift N)) (Syn.shift N))

ipra_subst integer
ipra_subst integralRow [Syn.subst_shift,Syn.shift_subst,subst_cell,subst_integer]
ipra_subst integral [Syn.subst_shift,Syn.shift_subst,subst_integralRow]
ipra_subst column
ipra_subst lattice [Syn.subst_shift,Syn.shift_subst,subst_column,subst_accepts,subst_integral]
ipra_subst coordinates [Syn.subst_shift,Syn.shift_subst,subst_lattice,subst_integral,subst_rightMap]

variable {D : Split} {p i f N x x' y X G : PTm n}

theorem reindex (hp : Γ ⊢[PRAAx] Primes.prime p)
    (e : Γ ⊢[PRAAx] code D p i f x ≐ code D p i f x')
    (h : Γ ⊢[PRAAx] lattice D p i f N x y X) :
    Γ ⊢[PRAAx] lattice D p i f N x' y X := by
  refine .andI h.andE₁ ?_
  ipra_enter [hk] with [hp,e] using [Fermat.subst_prime,subst_code,subst_accepts,subst_column]
  exact transfer D _ _ _ _ _ _ hp e (h.andE₂.allOpen.wk.impE hk)

theorem transition (hp : Γ ⊢[PRAAx] Primes.prime p)
    (e : Γ ⊢[PRAAx] code D p i f x ≐ code D p i f x')
    (h : Γ ⊢[PRAAx] lattice D p i f N x y X)
    (g : Γ ⊢[PRAAx] coordinates D p i f N x' y G) :
    Γ ⊢[PRAAx] integral (rightMap G X N N N) N := by
  have u := reindex hp e h
  ipra_elim g at X with [u] using [coordinates,subst_lattice,subst_integral,subst_rightMap]

#print axioms transition

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborIntegral
