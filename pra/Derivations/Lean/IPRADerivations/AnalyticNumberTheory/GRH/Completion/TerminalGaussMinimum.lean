import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGaussCoefficient

/-! The selected entry is nonzero and in range. Compare its integer price, including the prime weight, with every other nonzero coefficient of the same factor. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGauss

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (scalarZero scalarOne)
open RationalPrimeValuation (value nonzero value_multiply value_ratio subst_nonzero subst_value)
open TerminalIndexedCharge (weight subst_weight)
open TerminalIndexedValuation (pays subst_pays)
open TerminalLatticeChart (pick pick_ok pick_min tilt subst_tilt strict_tilt)
open TerminalNewtonPrefix (subst_zle)
open PolynomialBisection (zle_congr)
open TerminalLocalIndex (discrete)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (p a b P N m : PTm n)

def lead := nonzero (entry P zero) ⋏ ZT.eq (value p (entry P zero)) (ZT.ofNat zero)
ipra_subst lead

theorem index_ok (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] lead p P) :
    let i := index p a b P N m
    Γ ⊢[PRAAx] le i N ⋏ nonzero (entry P i) := by
  have f := pick_ok row p m zero zero (pack p a b P) N (zero_le _)
    (read p a b P zero hp h.andE₁).andE₁
  have u := f.andE₂
  ipra_rw [lookup] at u
  exact .andI f.andE₁ (TerminalIndexedFactors.factors _ _ u).andE₂

theorem tilted (l : PTm n) (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] lead p P)
    (hl : Γ ⊢[PRAAx] le l N) (nz : Γ ⊢[PRAAx] nonzero (entry P l)) :
    let i := index p a b P N m
    Γ ⊢[PRAAx] zle (tilt m zero i (price p a b P i)) (tilt m zero l (price p a b P l)) := by
  intro i
  have u := read p a b P i hp (index_ok p a b P N m hp h).andE₂
  have v := read p a b P l hp nz
  have r := pick_min row p m zero zero (pack p a b P) N l hl v.andE₁
  change Γ ⊢[PRAAx] zle (tilt m zero i (value p (inst2 row i (pack p a b P))))
    (tilt m zero l (value p (inst2 row l (pack p a b P)))) at r
  refine zle_congr ?_ ?_ r
  · unfold tilt
    simp only [ZT.toZ_add,ZT.toZ_mul,ZT.toZ_eq u.andE₂]
  · unfold tilt
    simp only [ZT.toZ_add,ZT.toZ_mul,ZT.toZ_eq v.andE₂]

theorem minimum (l : PTm n) (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] lead p P)
    (cap : Γ ⊢[PRAAx] le N m)
    (hl : Γ ⊢[PRAAx] le l N) (nz : Γ ⊢[PRAAx] nonzero (entry P l)) :
    Γ ⊢[PRAAx] zle (price p a b P (index p a b P N m)) (price p a b P l) := by
  have u := tilted p a b P N m l hp h hl nz
  have v := le_trans (index_ok p a b P N m hp h).andE₁ cap
  unfold tilt at u
  apply discrete _ _ m
  ipra_zle zsl u + sl v + sl (zero_le l)

theorem nonpositive (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] lead p P)
    (cap : Γ ⊢[PRAAx] le N m) :
    Γ ⊢[PRAAx] zle (price p a b P (index p a b P N m)) (ZT.ofNat zero) := by
  have r := minimum p a b P N m zero hp h cap (zero_le _) h.andE₁
  refine zle_congr rfl ?_ r
  unfold price cost
  rw [ZT.toZ_add,ZT.toZ_mul,ZT.toZ_eq h.andE₂,ZT.toZ_ofNat,Q.mk_zero,map_zero]
  ring

#print axioms index_ok
#print axioms tilted
#print axioms minimum
#print axioms nonpositive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGauss
