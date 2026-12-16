import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalComputedOrbit
import IPRADerivations.Combinatorics.WeightedTests.SpreadReferenceCounts

/-! # One reference moment for the two orbit tests

Both projections use the same labelled table. They need separate
decoders, output maps and estimates for the individual pairs.
The reference count D counts classes. The matrix dimension s can
also include all the coordinates of each class. -/

set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers)
open Slots (space threshold normData)
open RationalMatrixFamilies
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem same_cost {c : PairData} {J u t W e v F : PTm n}
    (ht : Γ ⊢[PRAAx] le one t) (he : Γ ⊢[PRAAx] le one e)
    (rows : Γ ⊢[PRAAx] c.rates.sameRows c.label J u e v (W * F)) :
    Γ ⊢[PRAAx] c.rates.localCosts c.label J t u (e*v) (W * (t*t*F)) := by
  have swap : Γ ⊢[PRAAx] W * (t*t*F) ≐ t*t*(W*F) := by ipra_ring
  ipra_rw [swap] using [Fibers.Rates.subst_localCosts]
  exact Fibers.Rates.localCosts_same ht he rows

def projectionData (S : Fibers.Reference) (a c : PairData)
    (p back p' back' tag X C E C' E' L : PTm 2)
    (H N s b K k q r ρ f d z z' R x B l w M Y T D W J u V J' u' V' : PTm n) :=
  let e := pw q f
  let idx := normData q r d (pw q (succ ρ)) (pw r (succ ρ)) f (space q d z) (space r d z') e
  le one T ⋏ allLabels tag N B K l ⋏
  S.moments M Y (succ ρ) (pw b (k*f)) W D ⋏
  (S.projection a.label a.rates.d p back J M u Y V T (succ ρ) b f ⋏
    covers a.out J N u ⋏
    a.selection true tag X (Listing.unlisted L) H s B N K J (T*D)
      (pw b (k*f)) u l w (Listing.data R N x)) ⋏
  (S.projection c.label c.rates.d p' back' J' M u' Y V' T (succ ρ) b f ⋏
    covers c.out J' N u' ⋏
    c.selection false tag X (threshold C E C' E') H s B N K J' (T*D) (pw b (k*f)) u' l w idx)

def projectedTests (S : Fibers.Reference) (a c : PairData)
    (p back p' back' tag X C E C' E' L : PTm 2)
    (H N s v b K k q r ρ f d z z' R x I B l w M Y T D W J u V J' u' V' : PTm n) :=
  a.rates.mixedRows a.label J u b (k*f) (q*r) (W*I) ⋏
  c.rates.sameRows c.label J' u' (pw (pw q f) k) v (W*(N*(s*s))) ⋏
  projectionData S a c p back p' back' tag X C E C' E' L
    H N s b K k q r ρ f d z z' R x B l w M Y T D W J u V J' u' V'

theorem common_of_projections {a c : PairData} {S : Fibers.Reference}
    {C E C' E' U tag X L p p' back back' : PTm 2}
    {G H A N m s v b y K k q r ρ f d z z' R x I B J J' W u u' l w M Y T D V V' : PTm n}
    (hb : Γ ⊢[PRAAx] le two b) (hnb : Γ ⊢[PRAAx] le (succ ρ) b)
    (hk : Γ ⊢[PRAAx] le (num 32000 * pw (succ ρ) (num 9)) k)
    (hf : Γ ⊢[PRAAx] le one f) (hq : Γ ⊢[PRAAx] le one q)
    (hM : Γ ⊢[PRAAx] le (b*b) (q*r))
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (h : Γ ⊢[PRAAx] remaining C E U (byOutput tag X) L G H A N m s v b y K
      (groupData B s l w) k q ρ f d z R x I)
    (pairs : Γ ⊢[PRAAx] projectedTests S a c p back p' back' tag X C E C' E' L
      H N s v b K k q r ρ f d z z' R x I B l w M Y T D W J u V J' u' V') :
    Γ ⊢[PRAAx] commonBounds C E C' E' U (byOutput tag X) L G H A N m s v b y K
      (groupData B s l w) k q r ρ f d z z' R x I := by
  unfold projectedTests at pairs
  ipra_rcases pairs as ⟨lowRows,highRows,raw⟩
  unfold projectionData at raw
  ipra_rcases raw as ⟨hT,cover,mom,err,high⟩
  have pos := le_trans Common.one_le_two hb
  have hn := Common.one_le_succ (Γ := Γ) ρ
  have lo := Fibers.Rates.localCosts_mixed hb hM lowRows
  have hi := same_cost (c := c) (pw_one_le pos (k*f)) (pw_one_le (pw_one_le hq f) k) highRows
  have mixed := Fibers.Reference.bounds hn hnb hk hb hf hT mom err.andE₁ err.andE₂.andE₁ lo
  have diag := Fibers.Reference.bounds hn hnb hk hb hf hT mom high.andE₁ high.andE₂.andE₁ hi
  exact common_of_estimates (a := a) (c := c) pos hs hp cover h
    (.andI mixed err.andE₂.andE₂) (.andI diag high.andE₂.andE₂)

#print axioms common_of_projections

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests
