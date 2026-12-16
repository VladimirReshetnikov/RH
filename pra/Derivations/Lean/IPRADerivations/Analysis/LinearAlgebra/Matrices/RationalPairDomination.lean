import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairAllocation
import IPRADerivations.Combinatorics.WeightedTests.SpreadFiberFamily

/-! # Domination of the two selected totals by allocated pairs

Both estimates use the same output-indexed matrix terms. The scale
of each pairing includes the mask and the denominator of the total
under consideration. -/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers (Family scaled scaled_at dominatesPortion subst_mass)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers subst_covers)
open RationalClearedSums (weights params subst_params)
open RationalFiniteSum (denominator subst_denominator)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {tag X L R link g : PTm 2} {H s N M K a b l z x v : PTm n}

def allLabels (tag : PTm 2) (M N K z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    covers tag (Syn.shift N) (Syn.shift K) (pairT (var 0) (Syn.shift z)))

def allocations (p : Family n) (mixed : Bool) (tag X L R link g : PTm 2)
    (H s N M K a b l z x v D : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    assigned mixed tag X L R p.out link p.weight (Syn.shift H) (Syn.shift s) (Syn.shift N)
      (Syn.shift K) (Syn.shift p.input) (Syn.shift a) (Syn.shift b) (Syn.shift p.outArg)
      (Syn.shift l) (Syn.shift z) (Syn.shift x) (Syn.shift p.weightArg)
      (inst2 g (var 0) (Syn.shift v) * (Syn.shift p.factor * Syn.shift D)) (var 0))

theorem squares_dominate (p : Family n) (hs : Γ ⊢[PRAAx] symmetric H s)
    (hp : Γ ⊢[PRAAx] positivePivots H s) :
    let Z := diagonalBody (byOutput tag X)
    let u := pieceData H s K (groupData N s z x)
    (Γ ⊢[PRAAx] allocations p false tag X L R link g H s N M K a b l z x v (denominator Z M u)) →
    (Γ ⊢[PRAAx] dominatesPortion p.out p.weight (scaled (weights Z)) g p.input M p.outArg
      p.weightArg (pairT p.factor (params Z M u)) v) := by
  intro Z u h
  unfold dominatesPortion
  ipra_enter [hi] with [hs,hp] using [subst_symmetric,subst_positivePivots,subst_mass,subst_inst2,subst_params]
  ipra_rw [scaled_at] using [subst_mass,subst_inst2]
  have e := square_assigned (h.allOpen.wk.impE hi)
  simp only [Syn.shift,Z,u,subst_denominator,subst_pieceData,subst_groupData] at e ⊢
  exact diagonal_output hs hp hi e

theorem mixed_dominate (p : Family n) (cover : Γ ⊢[PRAAx] allLabels tag M N K z) :
    let F := byOutput tag X
    let Z := errorBody (crossError (pieceSum F) F)
    let w := groupData N s z x
    let u := pairT K (errorData H H s (sumData s K w) w)
    (Γ ⊢[PRAAx] allocations p true tag X L R link g H s N M K a b l z x v (denominator Z M u)) →
    (Γ ⊢[PRAAx] dominatesPortion p.out p.weight (scaled (weights Z)) g p.input M p.outArg
      p.weightArg (pairT p.factor (params Z M u)) v) := by
  intro F Z w u h
  unfold dominatesPortion
  ipra_enter [hi] using [subst_mass,subst_inst2,subst_params]
  ipra_rw [scaled_at] using [subst_mass,subst_inst2]
  have e := signed_assigned (cover.allOpen.wk.impE hi) (h.allOpen.wk.impE hi)
  simp only [Syn.shift,F,Z,u,w,subst_pairT,subst_denominator,subst_errorData,subst_sumData,
    subst_groupData] at e ⊢
  exact mixed_output hi e

#print axioms squares_dominate
#print axioms mixed_dominate

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
