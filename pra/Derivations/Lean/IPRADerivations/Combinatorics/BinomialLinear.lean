import IPRADerivations.Combinatorics.BellPascalInversion
import IPRADerivations.Combinatorics.FallingFactorial
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.Rec2Tactic

/-! # The linear term of a binomial coefficient

The falling factorial (m)_{j+1} has linear term (−1)^j j! m.
The recurrence below computes an integer witness for the remaining
multiple of m² without division by m. Multiplying by (k+1)!/(j+1)!
then gives the cleared linear term for each j ≤ k. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Combinatorics.BinomialLinear

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (fact_dvd_fact)
open BellPascalInversion (ev od ev_zero ev_succ od_succ)
open Binomial (binom)
open FallingFactorial (ff_one ff_add ff_binom)
open StirlingPowers (ff ff_zero_above ff_mul congrFF)
open Vandermonde (gb gb_above)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m k j b : PTm n}

def sign (j : PTm n) : ZT n := ⟨ev j, od j⟩
ipra_subst sign [ZT.subst,ev,od,par]

theorem sign_zero : Γ ⊢[PRAAx] ZT.eq (sign (zero : PTm n)) (ZT.ofNat one) := by
  ipra_lc [sign,od] natEq (ev_zero (Γ := Γ)) - natEq (par_zero (Γ := Γ))

theorem sign_succ (j : PTm n) : Γ ⊢[PRAAx] ZT.eq (sign (succ j)) (-sign j) := by
  ipra_lc [sign] natEq (ev_succ (Γ := Γ) j) - natEq (od_succ (Γ := Γ) j)

theorem sign_sq (j : PTm n) : Γ ⊢[PRAAx] ZT.eq (sign j * sign j) (ZT.ofNat one) := by
  ipra_induct j (by trivial) using [subst_sign]
  · ipra_lc (ZT.toZ Γ (sign zero) + 1) * ZT.toZ_eq (sign_zero (Γ := Γ))
  · ipra_step [ih] using [subst_sign]
    ipra_scope i _ Δ
    ipra_lc (ZT.toZ Δ (sign (succ i)) - ZT.toZ Δ (sign i)) *
      ZT.toZ_eq (sign_succ (Γ := Δ) i) + ZT.toZ_eq ih

/-- If (m)_{j+1} = m (−1)^j j! + m² R_j, then
R_{j+1} = (m−1)_j − (j+1) R_j. -/
def step : PTm 3 :=
  pairT (ff (monus (var 2) one) (var 0) + succ (var 0) * sndT (var 1))
    (succ (var 0) * fstT (var 1))

def state (m j : PTm n) := ap2 (rec2 (pairT zero zero) step) j m
ipra_subst state [subst_ap2]

def tailTerm (m j : PTm n) : ZT n := ⟨fstT (state m j), sndT (state m j)⟩
ipra_subst tailTerm [ZT.subst,subst_fstT,subst_sndT,subst_state]

private theorem tail_zero (m : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (tailTerm m zero) (ZT.ofNat zero) := by
  have h : Γ ⊢[PRAAx] state m zero ≐ pairT zero zero := by ipra_rec2
  ipra_lc [tailTerm] natEq ((congrFst h).eqTrans (fst_pair _ _)) -
    natEq ((congrSnd h).eqTrans (snd_pair _ _))

private theorem tail_succ (m j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (tailTerm m (succ j))
      (ZT.ofNat (ff (monus m one) j) - ZT.ofNat (succ j) * tailTerm m j) := by
  have h : Γ ⊢[PRAAx] state m (succ j) ≐
      pairT (ff (monus m one) j + succ j * sndT (state m j)) (succ j * fstT (state m j)) := by
    ipra_rec2 [step,ff]
  ipra_lc [tailTerm] natEq ((congrFst h).eqTrans (fst_pair _ _)) -
    natEq ((congrSnd h).eqTrans (snd_pair _ _))

private theorem linear_step
    (ih : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (ff m (succ j)))
      (ZT.ofNat (m * fact j) * sign j + ZT.ofNat (m*m) * tailTerm m j)) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (ff m (succ (succ j))))
      (ZT.ofNat (m * fact (succ j)) * sign (succ j) + ZT.ofNat (m*m) * tailTerm m (succ j)) := by
  have first : Γ ⊢[PRAAx] ff m (succ j) ≐ m * ff (monus m one) j := by
    refine (congrFF (.eqRefl m) (show Γ ⊢[PRAAx] succ j ≐ one+j by ipra_ring)).eqTrans ?_
    exact (ff_add m one j).eqTrans (congrMul (ff_one m) (.eqRefl _))
  ipra_lc 𝔞 m * natEq first - natEq (ff_mul (Γ := Γ) m (succ j)) -
    𝔞 (succ j) * ZT.toZ_eq ih - 𝔞 (m*m) * ZT.toZ_eq (tail_succ (Γ := Γ) m j) -
    𝔞 (m * fact (succ j)) * ZT.toZ_eq (sign_succ (Γ := Γ) j) +
    𝔞 m * ZT.toZ Γ (sign j) * natEq (fact_succ (Γ := Γ) j zero)

theorem ff_linear (m j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (ff m (succ j)))
      (ZT.ofNat (m * fact j) * sign j + ZT.ofNat (m*m) * tailTerm m j) := by
  ipra_induct j (by trivial) using [ff,fact,subst_ap2,subst_sign,subst_tailTerm]
  · ipra_lc natEq (ff_one (Γ := Γ) m) - 𝔞 m * ZT.toZ Γ (sign zero) *
      natEq (fact_zero (Γ := Γ) zero) - 𝔞 m * ZT.toZ_eq (sign_zero (Γ := Γ)) -
      𝔞 (m*m) * ZT.toZ_eq (tail_zero (Γ := Γ) m)
  · ipra_step [ih] using [ff,fact,subst_ap2,subst_sign,subst_tailTerm]
    simp only [InductTactics.ztShift,ZT.subst_ofNat,PTm.subst_mul] at ih ⊢
    exact linear_step ih

theorem ff_gb (m j : PTm n) : Γ ⊢[PRAAx] ff m j ≐ fact j * gb m j := by
  ipra_cases (lt_or_le m j) as [above,inside]
  · exact (ff_zero_above above).eqTrans
      ((congrMul (.eqRefl (fact j)) (gb_above above)).eqTrans (mul_zero _)).eqSymm
  · have eq := (congrMul (Stirling.gle_of_le inside) (.eqRefl (binom m j))).eqTrans (one_mul _)
    exact (ff_binom inside).eqTrans (congrMul (.eqRefl _) eq.eqSymm)

def residual (m k j : PTm n) :=
  ZT.ofNat (quo (fact (succ k)) (fact (succ j))) * tailTerm m j
ipra_subst residual [fact,subst_tailTerm]

private theorem cleared (hj : Γ ⊢[PRAAx] le j k)
    (h : Γ ⊢[PRAAx] ff m (succ j) ≐ fact (succ j) * b) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (fact (succ k) * b))
      (ZT.ofNat (m * quo (fact (succ k)) (succ j)) * sign j + ZT.ofNat (m*m) * residual m k j) := by
  let d := quo (fact (succ k)) (fact (succ j))
  have split := fact_dvd_fact (Order.succ_le_succ hj)
  have q : Γ ⊢[PRAAx] quo (fact (succ k)) (succ j) ≐ fact j * d := by
    refine Division.quo_eq_mul (.eqRefl (succ j)) (split.eqTrans ?_)
    refine (congrMul (fact_succ j zero) (.eqRefl d)).eqTrans ?_
    ipra_ring
  have lhs : Γ ⊢[PRAAx] fact (succ k) * b ≐ d * ff m (succ j) := by
    refine (congrMul split (.eqRefl b)).eqTrans (.eqTrans ?_ (congrMul (.eqRefl d) h.eqSymm))
    ipra_ring
  ipra_lc [residual,d] natEq lhs + 𝔞 d * ZT.toZ_eq (ff_linear (Γ := Γ) m j) -
    𝔞 m * ZT.toZ Γ (sign j) * natEq q

/-- The guarded coefficient works for every m, including zero. -/
theorem gb_linear (m : PTm n) (hj : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (fact (succ k) * gb m (succ j)))
      (ZT.ofNat (m * quo (fact (succ k)) (succ j)) * sign j + ZT.ofNat (m*m) * residual m k j) :=
  cleared hj (ff_gb m (succ j))

/-- Absorb the outer sign of a Newton difference before summing the rows. -/
theorem signed_gb_linear (m : PTm n) (hj : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] ZT.eq (sign j * ZT.ofNat (fact (succ k) * gb m (succ j)))
      (ZT.ofNat (m * quo (fact (succ k)) (succ j)) +
        ZT.ofNat (m*m) * (sign j * residual m k j)) := by
  ipra_lc ZT.toZ Γ (sign j) * ZT.toZ_eq (gb_linear m hj) +
    𝔞 (m * quo (fact (succ k)) (succ j)) * ZT.toZ_eq (sign_sq (Γ := Γ) j)

theorem binom_linear (hj : Γ ⊢[PRAAx] le j k) (hm : Γ ⊢[PRAAx] le (succ j) m) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (fact (succ k) * binom m (succ j)))
      (ZT.ofNat (m * quo (fact (succ k)) (succ j)) * sign j + ZT.ofNat (m*m) * residual m k j) :=
  cleared hj (ff_binom hm)

#print axioms sign_zero
#print axioms sign_succ
#print axioms sign_sq
#print axioms ff_linear
#print axioms ff_gb
#print axioms gb_linear
#print axioms signed_gb_linear
#print axioms binom_linear

end LeanProofs.IPRA.Combinatorics.BinomialLinear
