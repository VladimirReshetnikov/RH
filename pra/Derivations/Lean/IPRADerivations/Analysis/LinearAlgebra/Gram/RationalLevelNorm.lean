import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFactorDivisibility
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalThreeMarks

/-! # Three local tests for two norm factors

Given complementary matrices B and D, the three tests read
divisibility by A on every row at p and q, and by C on the
final block at N. Only the first two primes must be distinct. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 44000

namespace LeanProofs.IPRA.Analysis.RationalNormRows

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (subst_dvd)
open RationalDoubleCoset (changeAt subst_changeAt threeMarks threeData subst_threeData
  three_level three_rows rowMarks marksAtLevel)
open RationalStarAlgebraTraceForm (blockMetric subst_blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def levelData (p q N U h B D : PTm n) :=
  threeData p q N (U*h) h (blockMetric B U h) (lastRows D U h)

def factorRows (L : PTm 2) (p q N U h A C d γ t u : PTm n) :=
  let z := fun l => changeAt L l (U*h) d γ t u
  fullFactor p A U h (z p) ⋏ fullFactor q A U h (z q) ⋏ finalFactor N C U h (z N)

ipra_subst levelData [subst_threeData,subst_blockMetric,subst_lastRows]
ipra_subst factorRows [subst_fullFactor,subst_finalFactor,subst_changeAt]

variable {p q N U h A B C D : PTm n}

theorem factor_level (hu : Γ ⊢[PRAAx] le one U)
    (ab : Γ ⊢[PRAAx] pair A B h (p*q)) (cd : Γ ⊢[PRAAx] pair C D h N) :
    Γ ⊢[PRAAx] marksAtLevel threeMarks (U*h) (p*q*N) (levelData p q N U h B D) :=
  three_level (repeat_integer U ab.andE₂.andE₁) (last_rows_integer hu cd.andE₂.andE₁)

theorem pair_primes (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (ltpq : Γ ⊢[PRAAx] lt p q) (ab : Γ ⊢[PRAAx] pair A B h (p*q)) :
    Γ ⊢[PRAAx] neg (dvd p q) ⋏ neg (dvd q p) ⋏ pair A B h (q*p) := by
  have pq : Γ ⊢[PRAAx] neg (dvd p q) := by
    have all := hq.andE₂
    ipra_elim all at p with [hp.andE₁,ltpq] using [subst_dvd]
  have qp := Common.not_dvd_of_lt (le_trans Common.one_le_two hp.andE₁) ltpq
  have rev : Γ ⊢[PRAAx] pair A B h (q*p) := by
    ipra_rw [mul_comm q p] using [subst_pair]
    exact ab
  exact .andI pq (.andI qp rev)

theorem factor_rows (L : PTm 2) (U d γ t u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (ltpq : Γ ⊢[PRAAx] lt p q) (hn : Γ ⊢[PRAAx] prime N)
    (ab : Γ ⊢[PRAAx] pair A B h (p*q)) (cd : Γ ⊢[PRAAx] pair C D h N) :
    Γ ⊢[PRAAx] Fm.iff (rowMarks L threeMarks (U*h) d (levelData p q N U h B D) γ t u)
      (factorRows L p q N U h A C d γ t u) := by
  ipra_rcases pair_primes hp hq ltpq ab as ⟨pq,qp,rev⟩
  exact (three_rows L (U*h) h (blockMetric B U h) (lastRows D U h) d γ t u hp hq hn).iffTrans
    (.iffAnd (full_factor U _ hp pq ab) (.iffAnd (full_factor U _ hq qp rev) (final_factor U _ hn cd)))

#print axioms factor_level
#print axioms pair_primes
#print axioms factor_rows

end LeanProofs.IPRA.Analysis.RationalNormRows
