import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectEnumeration
import IPRADerivations.Foundations.GcdSubstitution
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CrtBijection

/-! # Two coprime reductions determine a bounded rectangular key -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.CrtBijection (crt_inj)
open GaussianPolynomialDeterminantTerms (cell subst_cell)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M p q h t i j k l : PTm n}

def reduceKey (M h t p k : PTm n) := rectKey (readRect M h t k) h t p

ipra_subst reduceKey [subst_rectKey,subst_readRect]

theorem reduceKey_digit (M p k : PTm n) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j t) :
    Γ ⊢[PRAAx] digit p (cell (readRect M h t k) i j) ≐ rem (readDigit M t k i j) p := by
  ipra_rw [readRect_at M k hi hj] using [subst_digit]
  unfold digit RationalPrimeDivisibility.pairRepresentative
  ipra_rw* [fst_pair,snd_pair,mul_zero,add_zero]

def coprimeLevel (q p : PTm n) := gcd q p ≐ one
theorem subst_coprimeLevel {m : ℕ} (σ : Fin n → PTm m) (q p : PTm n) :
    (coprimeLevel q p).subst σ = coprimeLevel (Syn.subst σ q) (Syn.subst σ p) := by
  simp only [coprimeLevel,Fm.subst,LeanProofs.IPRA.Foundations.GcdSubstitution.subst_gcd,
    one,PTm.subst_succ,PTm.subst_zero]

theorem reduceKey_injective (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p)
    (cop : Γ ⊢[PRAAx] gcd q p ≐ one) (level : Γ ⊢[PRAAx] M ≐ q*p)
    (hk : Γ ⊢[PRAAx] lt k (pw (pw M t) h)) (hl : Γ ⊢[PRAAx] lt l (pw (pw M t) h))
    (a : Γ ⊢[PRAAx] reduceKey M h t q k ≐ reduceKey M h t q l)
    (b : Γ ⊢[PRAAx] reduceKey M h t p k ≐ reduceKey M h t p l) :
    Γ ⊢[PRAAx] k ≐ l := by
  have hm := le_congr (.eqRefl _) level.eqSymm (Common.one_le_mul _ _ hq hp)
  refine eq_of_readDigit hm hk hl ?_
  unfold sameDigits
  change Γ ⊢[PRAAx] coprimeLevel q p at cop
  ipra_enter [hi,hj] with [a,b,hq,hp,cop,hm,level] using [subst_reduceKey,subst_readDigit,subst_coprimeLevel]
  have x := rectKey_entry hq a hi hj
  have y := rectKey_entry hp b hi hj
  have nz := Common.pos_of_one_le hm
  exact crt_inj (Common.pos_of_one_le hq) (Common.pos_of_one_le hp) cop
    (lt_congr (.eqRefl _) level (div_mod_at nz).andE₂)
    (lt_congr (.eqRefl _) level (div_mod_at nz).andE₂)
    ((reduceKey_digit _ _ _ hi hj).eqSymm.eqTrans (x.eqTrans (reduceKey_digit _ _ _ hi hj)))
    ((reduceKey_digit _ _ _ hi hj).eqSymm.eqTrans (y.eqTrans (reduceKey_digit _ _ _ hi hj)))

#print axioms reduceKey_injective

end LeanProofs.IPRA.Analysis.RationalLatticeBox
