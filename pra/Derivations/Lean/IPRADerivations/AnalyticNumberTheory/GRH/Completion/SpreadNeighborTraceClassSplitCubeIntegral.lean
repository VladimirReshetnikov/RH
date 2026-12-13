import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCubeInverse

/-! Replace the modular frame by a unimodular integral frame with columns
(x,1), (xw+1,w). Here x = −α and w inverts α−β modulo p³. The second
column therefore reduces to (−βw,w). -/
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

private theorem norm_congr (u : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (a : Γ ⊢[PRAAx] rem x M ≐ rem i M) (b : Γ ⊢[PRAAx] rem y M ≐ rem j M) :
    Γ ⊢[PRAAx] rem (normColumn x y) M ≐ rem (normColumn i j) M :=
  rem_add_congr u
    (rem_mul_congr2 u a (rem_add_congr u (rem_mul_congr2 u (.eqRefl _) a) (rem_mul_congr2 u (.eqRefl _) b)))
    (rem_mul_congr2 u b (rem_add_congr u (rem_mul_congr2 u (.eqRefl _) a) (rem_mul_congr2 u (.eqRefl _) b)))

private theorem norm_scale (u : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (d : Γ ⊢[PRAAx] dvd M (normColumn x y)) (w : PTm n) :
    Γ ⊢[PRAAx] dvd M (normColumn (w*x) (w*y)) := by
  have e : Γ ⊢[PRAAx] normColumn (w*x) (w*y) ≐ normColumn x y * (w*w) := by
    unfold normColumn
    ipra_ring
  exact (congrAp2 remF e (.eqRefl M)).eqTrans (dvd_mul' u _ d)

private theorem norm_flip (u : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (d : Γ ⊢[PRAAx] dvd M (normColumn x (pred M))) :
    Γ ⊢[PRAAx] dvd M (normColumn (pred M*x) one) := by
  have h : Γ ⊢[PRAAx] rem one M ≐ rem (pred M*pred M) M := by
    refine rem_eq_of_eq (k₁ := pred M) (k₂ := one) u ?_
    ipra_lc (𝔞 (pred M) - 1) * natEq u
  exact (norm_congr u (.eqRefl _) h).eqTrans (norm_scale u d (pred M))

theorem shear_norm {a b : PTm n} (u : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (d : Γ ⊢[PRAAx] dvd M (normColumn b (pred M)))
    (h : Γ ⊢[PRAAx] rem (a*w+b*(pred M*w)) M ≐ rem one M) :
    Γ ⊢[PRAAx] dvd M (normColumn (pred M*a*w+one) w) := by
  have r : Γ ⊢[PRAAx] rem (pred M*a*w+one) M ≐ rem (w*(pred M*b)) M := by
    refine (rem_add_congr u (.eqRefl _) h.eqSymm).eqTrans
      (rem_eq_of_eq (k₁ := zero) (k₂ := a*w) u ?_)
    ipra_lc -𝔞 a * 𝔞 w * natEq u
  have e : Γ ⊢[PRAAx] w ≐ w*one := by ipra_ring
  exact (norm_congr u r (congrAp2 remF e (.eqRefl _))).eqTrans
    (norm_scale u (norm_flip u d) w)

def shear (p q : PTm n) := pred (cube p)*alphaCube p q
ipra_subst shear [subst_cube, subst_alphaCube]

theorem unimodular_columns (hp : Γ ⊢[PRAAx] Primes.prime p) (hq : Γ ⊢[PRAAx] le one q)
    (a : Γ ⊢[PRAAx] rem p (progression q) ≐ one) :
    let X := shear p q
    let W := invRoot p q
    Γ ⊢[PRAAx] dvd (cube p) (normColumn X one) ⋏ dvd (cube p) (normColumn (X*W+one) W) :=
  let h := cube_isotropic hp hq a
  .andI (norm_flip (cube_pos hp) h.andE₁)
    (shear_norm (cube_pos hp) h.andE₂ (cube_inverse hp hq a).andE₁)

#print axioms unimodular_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
