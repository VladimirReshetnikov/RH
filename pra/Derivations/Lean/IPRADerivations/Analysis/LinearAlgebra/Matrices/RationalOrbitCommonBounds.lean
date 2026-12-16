import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitMeetDiagonal
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalResidualInclusion
import IPRADerivations.Combinatorics.WeightedTests.SpreadUnlisted

/-! # One error estimate for both ranks

The threshold sum and the mixed and cutoff bounds are independent
of the assignment. Only the open diagonal uses the maximizing word. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8800

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Combinatorics.WeightedTests
open Slots (radix size firstVacant state space zeroList subst_zeroList vacant)
open RationalMatrixFamilies (diagonalBody pieceData)
open RationalFiniteSum (denominator)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerAbsorption (remainder)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerScore (multiplier)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def firstZeros (C E L : PTm 2) (q d f z R N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶ zeroList C E L (Syn.shift q) (Syn.shift d)
    (var 0) (Syn.shift z) (Syn.shift R) (Syn.shift N) (Syn.shift x))

ipra_subst firstZeros [Syn.shift_subst,Syn.subst_shift]

theorem firstZeros_at {C E L : PTm 2} {q d f z R N x j : PTm n}
    (h : Γ ⊢[PRAAx] firstZeros C E L q d f z R N x) (hj : Γ ⊢[PRAAx] lt j f) :
    Γ ⊢[PRAAx] zeroList C E L q d j z R N x := by
  ipra_elim h at j with [hj] using [firstZeros,subst_zeroList]

def commonBounds (C E C' E' U F L : PTm 2)
    (G H A N m s v b y K w k q r ρ f d z z' R x I : PTm n) :=
  let S := programs C E U F L G H A N m s b y K w k q ρ f d z R x
  let i := S.selected U G H A N m s b y
  let Q := denominator (diagonalBody F) N (pieceData H s K w)
  let P := multiplier S.rank b k S.fixerArg i v
  let O := diagonal F S.fixer (remainder S.closed) H N s K w (pairT i S.fixerArg) S.testArg
  firstZeros C E L q d f z R N x ⋏
  residualBound U F (Listing.unlisted L) G H A N m s K y w (Listing.data R N x) b I (k*f) ⋏
  le (pw (pw q f) k*(v*above C E C' E' F H N s K w q r ρ f d z z' (pw q f)))
    (pw (pw b (two*f)) k*(Q*(N*(s*s)))) ⋏
  (lt (size (radix (pw q ρ)) f i) f ⟶
    le (pw b (num 4)*(P*O)) ((pw b (num 4)+one)*(Q*(N*(s*s)))))

theorem moments_of_common {C E C' E' U F L : PTm 2}
    {G H A N m s v b y K w k q r ρ f d z z' R x I : PTm n}
    (hp : Γ ⊢[PRAAx] prime q) (hr : Γ ⊢[PRAAx] le one r)
    (hd : Γ ⊢[PRAAx] le one d) (hρ : Γ ⊢[PRAAx] le one ρ) (hR : Γ ⊢[PRAAx] le one R)
    (h : Γ ⊢[PRAAx] commonBounds C E C' E' U F L G H A N m s v b y K w k q r ρ f d z z' R x I) :
    let S := programs C E U F L G H A N m s b y K w k q ρ f d z R x
    Γ ⊢[PRAAx] S.rankMoments U F G H A N m s v b y K w I q ρ f := by
  intro S
  let i := S.selected U G H A N m s b y
  let j := firstVacant (radix (pw q ρ)) f i
  let a := state q d (pw q ρ) (space q d z)
  let V := (Assignment.matrices C E).action
  let Z := pairT i S.fixerArg
  have hq := le_trans Common.one_le_two hp.andE₁
  have err := h.andE₂.andE₁
  refine .andI ?_ ?_
  · ipra_enter [full]
    have sub := Listing.terminal_included (Γ := Γ) V L N Z j (pw q ρ) a q ρ (Listing.data R N x)
    exact .andI (full_diagonal C E C' E' U F L G H A N m s v b y K w k ρ f d z z' R x
      hq.wk hr.wk h.andE₂.andE₂.andE₁.wk full) (residual_of_included sub err).wk
  · ipra_enter [small] with [hp,hd,hρ,hR,h,err]
    have row := firstZeros_at h.andE₁ (vacant small).andE₁
    have sub := Listing.open_included V Z (pw q ρ) hp hd hρ hR row
    exact .andI (h.andE₂.andE₂.andE₂.impE small) (residual_of_included sub err)

#print axioms moments_of_common

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests
