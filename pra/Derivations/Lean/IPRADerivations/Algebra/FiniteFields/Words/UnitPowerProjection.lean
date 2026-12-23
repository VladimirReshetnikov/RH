import IPRADerivations.Algebra.FiniteFields.Words.UnitPowerBasis
import IPRADerivations.Algebra.FiniteFields.Words.MonicSignedMatrix
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedStackProjection

/-! # Lifted signed evaluation on the same unit orbits

The row labels are computed using the residue characteristic p at
every precision. Only the two root words and the coefficient ring
change when we pass to a power of p. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Algebra.FiniteFields.UnitPowers

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Algebra.PolynomialWords (primeWordAgreement subst_primeWordAgreement)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation subst_residueRelation)
open ModularArithmetic.PackedRectangle
open ReducedResidues.UnitOrbit (leader cycleCount)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H z b D k Z B : PTm n}

theorem project_block (f : PTm 2) (x j : PTm n)
    (cfg : Γ ⊢[PRAAx] signedOrbit p d H z b D) (hk : Γ ⊢[PRAAx] le one k)
    (hZ : Γ ⊢[PRAAx] lt Z (pw (pw p k) d)) (hB : Γ ⊢[PRAAx] lt B (pw (pw p k) d))
    (ez : Γ ⊢[PRAAx] primeWordAgreement (pw p k) p d Z z)
    (eb : Γ ⊢[PRAAx] primeWordAgreement (pw p k) p d B b) :
    let q := pw p k
    let J := residueRelation p q d H
    let blockQ := inst2 (blockBody f) j (data p q d J Z B D x)
    Γ ⊢[PRAAx] lt blockQ (size q d (two*phi D)) ⋏
      changeBase q p d (two*phi D) blockQ ≐ inst2 (blockBody f) j (data p p d H z b D x) := by
  intro q J blockQ
  unfold signedOrbit at cfg
  ipra_rcases cfg as ⟨h,hz,_,_,_,hb,_,_⟩
  have hq := le_trans (WordField.pos h) (le_base_pw hk)
  have top := block_at f p q d J Z B D x j (Γ := Γ)
  have low := block_at f p p d H z b D x j (Γ := Γ)
  let i := leader f D (p*p) x j
  have bound := signed_matrix_lt_of_pos d J (point q d J Z D i) B (phi D) hq
  have e := signed_matrix_power_project (ReducedResidues.label D i) (phi D)
    h hk hZ hz.andE₁ hB hb ez eb
  exact .andI (lt_congr top.eqSymm (.eqRefl _) bound)
    ((changeBase_eq _ _ _ _ top).eqTrans (e.eqTrans low.eqSymm))

theorem project_matrix (f : PTm 2) (x : PTm n)
    (cfg : Γ ⊢[PRAAx] signedOrbit p d H z b D) (hk : Γ ⊢[PRAAx] le one k)
    (hZ : Γ ⊢[PRAAx] lt Z (pw (pw p k) d)) (hB : Γ ⊢[PRAAx] lt B (pw (pw p k) d))
    (ez : Γ ⊢[PRAAx] primeWordAgreement (pw p k) p d Z z)
    (eb : Γ ⊢[PRAAx] primeWordAgreement (pw p k) p d B b) :
    let q := pw p k
    let J := residueRelation p q d H
    Γ ⊢[PRAAx] changeBase q p (d * cycleCount f D (p*p) x) (two*phi D)
      (matrixOver f p q d J Z B D x) ≐ matrix f p d H z b D x := by
  dsimp only [matrix,matrixOver]
  have hp := WordField.pos cfg.andE₁
  apply changeBase_stack hp (le_trans hp (le_base_pw hk)) cfg.andE₁.andE₂.andE₁
  ipra_enter [_hj] with [cfg,hk,hZ,hB,ez,eb] using
    [subst_signedOrbit,subst_primeWordAgreement,subst_data,subst_residueRelation,
     phi,pw,subst_ap2]
  exact project_block f (Syn.shift x) (var 0) cfg hk hZ hB ez eb

theorem monic_basis {f : PTm 2} {x : PTm n}
    (cfg : Γ ⊢[PRAAx] signedOrbit p d H z b D)
    (dim : Γ ⊢[PRAAx] d * cycleCount f D (p*p) x ≐ two * phi D)
    (hk : Γ ⊢[PRAAx] le one k)
    (hZ : Γ ⊢[PRAAx] lt Z (pw (pw p k) d)) (hB : Γ ⊢[PRAAx] lt B (pw (pw p k) d))
    (ez : Γ ⊢[PRAAx] primeWordAgreement (pw p k) p d Z z)
    (eb : Γ ⊢[PRAAx] primeWordAgreement (pw p k) p d B b) :
    let q := pw p k
    let J := residueRelation p q d H
    let U := matrixOver f p q d J Z B D x
    let N := two * phi D
    let V := frameInverse q N N U
    Γ ⊢[PRAAx] basisChange q N U V ⋏
      changeBase q p N N U ≐ matrix f p d H z b D x ⋏
      changeBase q p N N V ≐ frameInverse p N N (matrix f p d H z b D x) := by
  intro q J U N V
  have hq := le_trans (WordField.pos cfg.andE₁) (le_base_pw hk)
  have hu := matrixOver_lt f p d J Z B D x hq
  have e : Γ ⊢[PRAAx] changeBase q p (d * cycleCount f D (p*p) x) N U ≐ matrix f p d H z b D x :=
    project_matrix f x cfg hk hZ hB ez eb
  ipra_rw [dim] at hu using [subst_size]
  ipra_rw [dim] at e using [subst_changeBase]
  have lift := lifted_basis cfg dim hk hu e
  exact .andI lift.andE₁ (.andI e lift.andE₂)

#print axioms project_block
#print axioms project_matrix
#print axioms monic_basis

end LeanProofs.IPRA.Algebra.FiniteFields.UnitPowers
