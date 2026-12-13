import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCubeNorm

/-! The two columns (A,−1), (B,−1) have inverse rows (w,Bw), (−w,−Aw)
over the residue ring, where w inverts A−B. All entries use natural lifts. -/
set_option autoImplicit false
set_option maxHeartbeats 230000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr rem_mul_congr2)
open LeanProofs.IPRA.Foundations.ChineseRemainder (eq_add_quo_of_rem_eq rem_eq_of_eq)
variable {d t E : PTm n}

variable {M H z : PTm n}

variable {w : PTm n}

theorem product_formula (u : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (e : Γ ⊢[PRAAx] rem x M ≐ rem (y+z) M)
    (h : Γ ⊢[PRAAx] rem (z*w) M ≐ rem one M) :
    let T := pred M
    Γ ⊢[PRAAx] (rem (x*w+y*(T*w)) M ≐ rem one M) ⋏
      dvd M (x*(y*w)+y*(T*x*w)) ⋏ dvd M (T*w+T*(T*w)) ⋏
      (rem (T*(y*w)+T*(T*x*w)) M ≐ rem one M) := by
  have r : Γ ⊢[PRAAx] rem (x*w+y*(pred M*w)) M ≐ rem one M := by
    refine Prf.eqTrans (rem_eq_of_eq (k₁ := quo (y+z) M*w) (k₂ := (y+quo x M)*w) u ?_) h
    ipra_lc 𝔞 w * natEq (eq_add_quo_of_rem_eq u e) - 𝔞 y * 𝔞 w * natEq u
  refine .andI r (.andI (dvd_of_eq' u (w := x*y*w) ?_)
    (.andI (dvd_of_eq' u (w := pred M*w) ?_) ?_))
  · ipra_lc -𝔞 (x*y*w) * natEq u
  · ipra_lc -𝔞 (pred M*w) * natEq u
  · refine Prf.eqTrans (rem_eq_of_eq (k₁ := x*w) (k₂ := pred M*x*w) u ?_) r
    ipra_lc (1-𝔞 (pred M)) * 𝔞 x * 𝔞 w * natEq u

theorem cube_inverse (hp : Γ ⊢[PRAAx] Primes.prime p) (hq : Γ ⊢[PRAAx] le one q)
    (a : Γ ⊢[PRAAx] rem p (progression q) ≐ one) :
    let M := cube p
    let T := pred M
    let A := alphaCube p q
    let B := betaCube p q
    let v := invRoot p q
    Γ ⊢[PRAAx] (rem (A*v+B*(T*v)) M ≐ rem one M) ⋏
      dvd M (A*(B*v)+B*(T*A*v)) ⋏ dvd M (T*v+T*(T*v)) ⋏
      (rem (T*(B*v)+T*(T*A*v)) M ≐ rem one M) :=
  product_formula (cube_pos hp) (cube_roots hp hq a).andE₂.andE₂ (inverse_root hp hq a)

#print axioms cube_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
