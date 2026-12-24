import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonWeightedKernel
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ResidueGcdInduction
import IPRADerivations.Core.RewriteTactics

/-! # The weighted Newton kernel satisfies the residue distribution law -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonWeightedKernel

open_ipra
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (scalarZero subst_scalarZero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : PTm 2} {N x p M : PTm n}

/-- Every parameter gives a canonical rational sum. -/
theorem regular (f : PTm 2) (N y : PTm n) :
    Γ ⊢[PRAAx] ResidueLayer.regular (program f) N y :=
  .allI (program_well_formed f (rem (var 0) (Syn.shift N)) (Syn.shift y))

theorem rule (e : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hM : Γ ⊢[PRAAx] le one M)
    (hs : Γ ⊢[PRAAx] supported f (p*M) x) :
    Γ ⊢[PRAAx] ResidueLayer.rule (program f) (p*M) (data (p*M) e x) (pw p e) p M := by
  unfold ResidueLayer.rule
  ipra_enter with [hp,hM,hs] using [subst_supported,subst_data,pw,subst_ap2]
  exact orbit_distribution (Syn.shift e) (var 0) hp hM hs

/-- Distribution works for every divisor p ≥ 2, without a primality assumption. -/
theorem at_factor (e : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hs : Γ ⊢[PRAAx] supported f N x) :
    Γ ⊢[PRAAx] ResidueLayer.atPrime (program f) N (data N e x) e p := by
  unfold ResidueLayer.atPrime
  ipra_enter [hM,eq] with [hp,hs] using [subst_supported,subst_data]
  ipra_rw [eq] at hs using [subst_supported]
  ipra_rw [eq] using [ResidueLayer.subst_rule,subst_data,pw,subst_ap2]
  exact rule (Syn.shift e) hp hM hs

theorem distributes (e : PTm n) (hs : Γ ⊢[PRAAx] supported f N x) :
    Γ ⊢[PRAAx] ResidueLayer.distributes (program f) N (data N e x) e := by
  unfold ResidueLayer.distributes
  ipra_enter [hp] with [hs] using [subst_supported,subst_data]
  exact at_factor (Syn.shift e) hp.andE₁ hs

/-- For unit-supported weights the unit equations imply every row equation.
The row index t is arbitrary, including multiples of the modulus. -/
theorem vanish {e : PTm n} (t : PTm n) (hn : Γ ⊢[PRAAx] le one N)
    (he : Γ ⊢[PRAAx] le one e) (hs : Γ ⊢[PRAAx] supported f N x)
    (hu : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      gcd (var 0) (Syn.shift N) ≐ one ⟶
      kernel f (Syn.shift N) (Syn.shift e) (var 0) (Syn.shift x) ≐ scalarZero)) :
    Γ ⊢[PRAAx] kernel f N e t x ≐ scalarZero := by
  have small := (div_mod_at (x := t) (Common.pos_of_one_le hn)).andE₂
  refine (orbit_at f N e t x).eqSymm.eqTrans
    (ResidueLayer.vanish hn (regular f N _) (distributes e hs) he ?_ small)
  unfold ResidueLayer.units
  ipra_enter [ht,cop] using [subst_data,subst_inst2,subst_scalarZero,↓Gcd.subst_gcd]
  exact (program_at f _ _ _ _).eqTrans ((hu.allOpen.wk.wk.impE ht).impE cop)

#print axioms vanish
#print axioms regular
#print axioms rule
#print axioms at_factor
#print axioms distributes

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonWeightedKernel
