import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussReadback

/-! When the detector phase vanishes, the retained real channel
contributes at least W−1 signed units. This uses the sampled value
at zero directly and the one-unit rounding error. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadNeighborTable (realIndex subst_realIndex real_value upper represents_rounded close)
open GaussianRationalHorner (ofGaussian_represents represents_rescale represents_congr)
open GaussianRationalMetric (qsub_represents)
open GaussianRootAlgebra (equal_refl re_sub re_scale)
open SpreadNeighborBox (frequencies)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem zero_lower (q W : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hw : Γ ⊢[PRAAx] le one W) :
    Γ ⊢[PRAAx] le (two*W+W) (realIndex q W zero+one) := by
  have t := represents_rescale _ _ _ W (ofGaussian_represents (Γ := Γ)
    (ComplexLogarithmRemainder.oneCode : PTm n) one (le_refl _))
  have u := represents_congr (ChangedLevelPrimeIdentity.root_at_zero
    (SpreadNeighborTable.clock q W) q hq).eqSymm (equal_refl _) (one_mul _) t
  have b := qsub_represents _ _ _ _ _ hw u (represents_rounded q W zero hw)
  refine upper _ _ _ _ _ _ _ _ hw hw (by ipra_le!) b (close q W zero hq hw hq) ?_
  rw [re_sub,re_scale,real_value,ComplexLogarithmRemainder.oneCode,
    ComplexLogarithmRemainder.eval_re_code,ZT.toZ_ofNat]
  ipra_simps
  ring

theorem hit_lower (B : Data) (b q y R w : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (cut : Γ ⊢[PRAAx] le q (succ (inst1 B.K y)))
    (hit : Γ ⊢[PRAAx] inst1 B.E (atChannel b q y) ≐ one)
    (eq : Γ ⊢[PRAAx] rem (combine q b (inst1 B.F y)
      (frequencies B.T B.V (inst1 B.F y) (inst1 B.D y) R q w y)) q ≐ zero) :
    let x := atChannel b q y
    let u := reduce q (inst1 B.D y) R w
    Γ ⊢[PRAAx] le (inst2 (model B).Z.M u x+unitAt B q y) (inst2 (model B).Z.P u x+one) := by
  intro x u
  have a := at_detector B b q y R w hq hit
  have e := a.andE₁
  ipra_rw [eq] at e using [subst_realIndex]
  have p := le_trans Common.one_le_two hq
  exact le_congr (congrAdd a.andE₂.eqSymm (.eqRefl _)) (congrAdd e.eqSymm (.eqRefl _))
    (zero_lower _ _ p (System.scale_positive _ _ _ _ p cut))

#print axioms hit_lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family
