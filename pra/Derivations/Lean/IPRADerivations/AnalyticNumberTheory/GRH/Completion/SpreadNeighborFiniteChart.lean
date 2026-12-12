import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborIntegralBasis
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborLocalChart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborBasisProducts

/-! Finite chart tests for a split neighbor.

For each oriented chart supply the basis images F, the inverse G
and the lifts R of its dual rows. The integral basis tables of the
target are fixed independently of the marked source. Test both F
and R against the local image matrices and test p²G against the
trace rows on just the N original basis vectors. The signed parts of
the latter matrix are stored in P. No test over arbitrary integral
matrices is needed here. The construction of these global tables and
the trace-isometry identity remain separate arithmetic inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborFiniteChart

open_ipra
open SpreadNeighborIntegral (column subst_column integral subst_integral)
open SpreadNeighborIntegralBasis (Basis shape subst_shape split data subst_data traceRow trace_form)
open SpreadNeighborDualChart (entries subst_entries evaluation subst_evaluation congruent)
open SpreadNeighborResidueMatrix (tests subst_tests extend)
open SpreadNeighborLocalChart (images subst_images criterion)
open SpreadNeighborNormalize (two_square)
open SpreadNeighborBasisChange (size subst_size inverse subst_inverse negative)
open SpreadNeighborBasisProducts (maps changed)
open SpreadNeighborLattice (preserves realizes)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rows (B : Basis) (p i f N y G R P : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ tests (traceRow B) (Syn.shift N)
    (Syn.shift p*Syn.shift p) (data (Syn.shift i) (Syn.shift f)
      (column (Syn.shift R) (Syn.shift y) (var 0)) (Syn.shift y))
    (Syn.shift G) (Syn.shift P) (var 0))

def localBases (H : SpreadNeighborBasisChange.Basis) (p i f x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    size H (Syn.shift p) (Syn.shift i) (pairT (var 0) (Syn.shift x)) ⋏
    inverse H (Syn.shift p) (Syn.shift i) (pairT (var 0) (Syn.shift x)))

def chart (B : Basis) (H : SpreadNeighborBasisChange.Basis) (r s : PTm 2)
    (p i f N x y F G R P : PTm n) :=
  let D := split B (negative H) H.mark
  let S := maps H r s
  shape B N (p*p) y ⋏ localBases H p i f x ⋏ images D S p i f N x y F ⋏
    images D S p i f N x y R ⋏ rows B p i f N y G R P

ipra_subst rows [Syn.subst_shift,Syn.shift_subst,subst_tests,subst_column,subst_data]
ipra_subst localBases [Syn.subst_shift,Syn.shift_subst,subst_size,subst_inverse]
ipra_subst chart [subst_shape,subst_localBases,subst_images,subst_rows]

variable {B : Basis} {H : SpreadNeighborBasisChange.Basis} {r s : PTm 2}
  {p i f N x y F G R P X : PTm n}

theorem entry (A v : PTm 2) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] shape B N (p*p) y) (g : Γ ⊢[PRAAx] rows B p i f N y G R P)
    (u : Γ ⊢[PRAAx] integral X N) :
    Γ ⊢[PRAAx] evaluation (split B A v) p i f N y G R X := by
  ipra_enter [ht] with [hp,h,u] using [Fermat.subst_prime,subst_shape,subst_integral,subst_entries]
  have w := g.allOpen.wk.impE ht
  ipra_enter [hk] with [hp,h,u,w,ht] using [Fermat.subst_prime,subst_shape,subst_integral,subst_tests,
    subst_column,subst_data,SpreadNeighborDualChart.subst_congruent,
    Analysis.GaussianRationalRightMapRank.subst_rightMap,Analysis.GaussianPolynomialDeterminantTerms.subst_cell,
    SpreadNeighborPairing.subst_pairing]
  ipra_rw [trace_form B A v _ _ _ _ _ _ _ _ h] using [SpreadNeighborDualChart.subst_congruent]
  exact extend _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two (two_square hp.andE₁)) w u ht hk

theorem sufficient (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] chart B H r s p i f N x y F G R P) :
    Γ ⊢[PRAAx] criterion (split B (negative H) H.mark) (maps H r s) p i f N x y F G R := by
  ipra_obtain ⟨size,bases,forward,lifts,read⟩ := h
  refine .andI ?_ (.andI forward (.andI lifts ?_))
  · ipra_enter [hl] with [hp] using [Fermat.subst_prime,SpreadNeighborLocalMap.subst_compatible]
    have g := bases.allOpen.wk.impE hl
    exact changed H _ _ _ _ _ _ _ hp g.andE₁ g.andE₂
  · ipra_enter [hi] with [hp,size,read] using
      [Fermat.subst_prime,subst_shape,subst_rows,subst_integral,subst_evaluation]
    exact entry _ _ hp size read hi

theorem realized {T : PTm 2} {M t : PTm n} (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] chart B H r s p i f N x y F G R P)
    (a : Γ ⊢[PRAAx] preserves T M N (pairT zero t) (pairT one y) F) :
    Γ ⊢[PRAAx] realizes (split B (negative H) H.mark) T p i f M N x y t F G :=
  SpreadNeighborLocalChart.chart hp (sufficient hp h) a

#print axioms realized

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborFiniteChart
