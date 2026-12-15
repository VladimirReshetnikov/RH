import IPRADerivations.Algebra.DividedPowers.PrimePowerRootLift
import IPRADerivations.Algebra.FiniteSeries.MonicTranslation

/-! # Adjoining a square root of a negative unit

At any odd prime power, form a monic algebra of degree 2D. Its generator
Y satisfies (Y² + δ)^D = pu. Correct Y by a finite series and normalize
to obtain a representative whose square is exactly −δ. A single row
suffices to read the two coefficient identities. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteAlgebra (doubled_degree)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open MonicCoefficients
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def monicRoot (p k D S u δ : PTm n) :=
  let q := pw p k
  let r := translatedRelation q p D u δ
  primePowerRoot q (two*D) r S p k D δ (basis q (two*D) one) (translatedParameter q p D S u δ)
omit [Coefficients] in
ipra_subst monicRoot [pw, subst_translatedRelation, subst_primePowerRoot, subst_basis,
  subst_translatedParameter]

variable [ModularCoefficients]

theorem constant_translated_square (c : TableContext Γ) (Y δ : PTm n) :
    constantTable c Y ^ 2 =
      constantTable c (translatedSquare c.q c.F c.R c.S Y δ) - tableScalar c δ := by
  unfold translatedSquare
  rw [constant_table_add, constant_table_power_two]
  exact (add_sub_cancel_right _ _).symm

theorem monic_root [MonicCoefficients] [CoordinateCoefficients] (p k D S u δ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k) (hD : Γ ⊢[PRAAx] le one D)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one) (unit : Γ ⊢[PRAAx] neg (dvd p δ)) :
    let q := pw p k
    let F := two*D
    let r := translatedRelation q p D u δ
    let α := monicRoot p k D S u δ
    Γ ⊢[PRAAx] coeffMul q F r S (coeffUnit q F r S) α ≐ α ⋏
      coeffMul q F r S α α ≐ coeffScale q F (pred q) (coeffScalar q F r S δ) := by
  intro q F r α
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have hF := le_trans Common.one_le_two (doubled_degree D hD)
  have hr := translated_relation_lt q p D u δ (le_trans Common.one_le_two hq)
  let c : TableContext Γ := ⟨q,F,r,S,one,hq,hF,hr⟩
  exact prime_power_root c p k D δ (basis q F one) (translatedParameter q p D S u δ)
    (coeffScale q F u (coeffUnit q F r S)) rfl hk (le_refl one) hp odd unit
    (constant_translated_square c _ δ) (translated_parameter_power q p D S u δ hq hD)

#print axioms subst_monicRoot
#print axioms constant_translated_square
#print axioms monic_root

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
