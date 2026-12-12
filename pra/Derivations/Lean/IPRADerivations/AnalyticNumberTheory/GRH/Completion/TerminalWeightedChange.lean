import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedPrice

/-! At an exceptional prime we may use different short columns.
Compare the two computed norms after clearing an index p^v in the
base field. Only the quotient on the right must be integral at p.
If a global factor already clears the index, take v = 0. -/

set_option autoImplicit false
set_option maxHeartbeats 510000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedChange

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticDivision (qmul_congr)
open PolynomialBisection (zle_congr)
open Primes (prime)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply product_denominator_positive)
open RationalDeterminantPrimeIntegral (integral)
open RationalGaussianEmbedding (embed_equal embed_multiply)
open RationalNormalForm (normalize_well_formed)
open RationalPolynomialBuffersGaussianEmbedding (canonical_equal_of_embedding)
open RationalPrimeValuation (nonzero value ratio value_ratio value_power value_multiply)
open RationalScalarPowerGaussianEmbedding (power)
open TerminalLocalPrime (rational)
open TerminalWeightedLocal (weighted right)
open TerminalWeightedPrice (price)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cleared (p m X Y T : PTm n) (v : ZT n) :=
  integral p T ⋏ rationalEq (multiply (power (ratio p v.pos v.neg) m) X) (multiply Y T)

def test (p r F m P Q h k d S X T : PTm n) (u v e : ZT n) :=
  TerminalWeightedPrice.pair p (ratio p u.pos u.neg) r F m P Q h k d ⋏
  cleared p m X (rational F m P Q h k d) T v ⋏
  zle (ZT.ofNat S*(ZT.ofNat (r+r)*u+v)) e

theorem transfer (p c X Y : PTm n) (e : Γ ⊢[PRAAx] rationalEq X Y)
    (h : Γ ⊢[PRAAx] weighted p c Y) : Γ ⊢[PRAAx] weighted p c X := by
  refine TerminalLocalCoefficient.transfer _ ?_ h
  exact canonical_equal_of_embedding _ _ (normalize_well_formed _ _ (product_denominator_positive _ _))
    (normalize_well_formed _ _ (product_denominator_positive _ _)) ((embed_multiply _ _).eqTrans
      ((qmul_congr (.eqRefl _) (embed_equal _ _ e)).eqTrans (embed_multiply _ _).eqSymm))

theorem charge (p m t X Y T : PTm n) (u v : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hn : Γ ⊢[PRAAx] nonzero X)
    (h : Γ ⊢[PRAAx] weighted p (power (power (ratio p u.pos u.neg) t) m) Y)
    (c : Γ ⊢[PRAAx] cleared p m X Y T v) :
    Γ ⊢[PRAAx] zle (-(value p X)) (ZT.ofNat m*(ZT.ofNat t*u+v)) := by
  have base := value_ratio p v.pos v.neg hp
  have scale := value_power p _ m hp base.andE₁
  have prod := value_multiply p _ X hp scale.andE₁ hn
  have paid := price p m t _ u hp prod.andE₁ (transfer _ _ _ _ c.andE₂ (right _ _ _ _ hp h c.andE₁))
  have cost : Γ ⊢[PRAAx] zle (-(ZT.ofNat m*v+value p X)) (ZT.ofNat m*(ZT.ofNat t*u)) := by
    refine zle_congr ?_ rfl paid
    rw [ZT.toZ_neg,ZT.toZ_eq prod.andE₂,ZT.toZ_add,ZT.toZ_eq scale.andE₂,ZT.toZ_mul,
      ZT.toZ_eq base.andE₂,ZT.toZ_neg,ZT.toZ_add,ZT.toZ_mul]
  ipra_zle zsl cost

theorem bound (p r F m P Q h k d S X T : PTm n) (u v e : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m) (hr : Γ ⊢[PRAAx] le r k)
    (hn : Γ ⊢[PRAAx] nonzero X)
    (a : Γ ⊢[PRAAx] test p r F m P Q h k d S X T u v e) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S*value p X)) (ZT.ofNat m*e) := by
  have cost := charge p m (r+r) X _ T u v hp hn
    (TerminalWeightedPrice.integral _ _ _ _ _ _ _ _ _ _ hp hm hr a.andE₁) a.andE₂.andE₁
  ipra_zle 𝔞 S*zsl cost + 𝔞 m*zsl a.andE₂.andE₂

#print axioms charge
#print axioms bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedChange
