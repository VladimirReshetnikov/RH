import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartLeft

/-! One fixed determinant of precision suffices for the polynomial
defects at all times. The map absorbing the defect is computed from
the normalized errors and the integral scaled left inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 6900

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPolynomialMonicNorm (input)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integralMatrix)
open RationalGaussianEmbedding (embed subst_embed)
open RationalMatrixProductDeterminant (product subst_product)
open RationalPrimeValuation (nonzero)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open TerminalIndexedCompanion (unit)
open TerminalIndexedLattice (walk)
open TerminalIndexedMatrix (lift mul subst_lift subst_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def precisionRow (F H c T K m i : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  defect (Syn.shift F) (Syn.shift H) (Syn.shift c) (Syn.shift T) (Syn.shift m) (Syn.shift i) (var 0) ≐
    qmul (embed (cost (vandermonde (Syn.shift T) (Syn.shift m)) (Syn.shift m)))
      (embed (cell (Syn.shift K) (Syn.shift i) (var 0))))

def precision (F H c T K m : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  precisionRow (Syn.shift F) (Syn.shift H) (Syn.shift c) (Syn.shift T) (Syn.shift K) (Syn.shift m) (var 0))

ipra_subst precisionRow [subst_defect,subst_cell,subst_qmul,subst_embed,subst_cost,subst_vandermonde,
  Syn.subst_shift,Syn.shift_subst]
ipra_subst precision [subst_precisionRow,Syn.subst_shift,Syn.shift_subst]

theorem paid_at (p C K m i j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (cost C m)) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (mul (lift (product K (left C m) m) m) (lift C m) m) i j ≐
      qmul (embed (cost C m)) (embed (cell K i j)) := by
  have a := multiply (Γ := Γ) (lift_rect K (left C m) m m m) (refl (lift C m) m m)
  have b := multiply (refl (lift K m) m m) (left_eq p C m hp hn)
  have t := trans (trans a (assoc _ _ _ _ _ _ _)) b
  exact (get t hi hj).eqTrans ((TerminalIndexedScale.right _ _ _ _ _ hi hj).eqTrans
    (qmul_congr (.eqRefl _) (matrix_lookup _ _ _ _ _ hi hj)))

theorem paid_errors (p F H c T K m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (cost (vandermonde T m) m))
    (h : Γ ⊢[PRAAx] precision F H c T K m) :
    Γ ⊢[PRAAx] errors F H c T (product K (left (vandermonde T m) m) m) m := by
  unfold errors errorRow
  ipra_enter [hi,hj] with [hp,hn,h] using [Fermat.subst_prime,RationalPrimeValuation.subst_nonzero,
    subst_cost,subst_precision,subst_defect,subst_cell,subst_lift,subst_mul,subst_vandermonde,
    subst_product,subst_left]
  ipra_scope [i,j] sh Δ shifting [K]
  ipra_specialize h at i as a with [hi] using [precision,subst_precisionRow]
  ipra_specialize a at j as b with [hj] using [precisionRow,subst_defect,subst_cell,subst_qmul,subst_embed,
    subst_cost,subst_vandermonde]
  exact b.eqTrans (paid_at _ _ K' _ _ _ hp hn hi hj).eqSymm

theorem split_of_precision (p F H c T K m i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] input F H m zero zero) (ht : Γ ⊢[PRAAx] good p T m)
    (z : Γ ⊢[PRAAx] firstIntegral p (image F H c T m) m)
    (hn : Γ ⊢[PRAAx] nonzero (cost (vandermonde T m) m))
    (hk : Γ ⊢[PRAAx] integralMatrix p K m) (e : Γ ⊢[PRAAx] precision F H c T K m) :
    Γ ⊢[PRAAx] integralMatrix p (product (vandermonde T m) (walk (action F H c m) (unit m) m i) m) m :=
  split p F H c T _ m i hp h ht z
    (TerminalIndexedLattice.compose _ _ _ _ hp hk
      (integral_left _ _ _ hp hn (integral_vandermonde _ _ _ hp ht))) (paid_errors _ _ _ _ _ _ _ hp hn e)

#print axioms paid_errors
#print axioms split_of_precision

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart
