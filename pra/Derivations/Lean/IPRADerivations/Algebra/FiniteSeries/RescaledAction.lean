import IPRADerivations.Algebra.FiniteSeries.UnscaledIsogeny
import IPRADerivations.Algebra.FiniteSeries.OffsetRescaleCoefficient
import IPRADerivations.Algebra.FiniteSeries.MapLeadingUnit
import IPRADerivations.Algebra.FiniteSeries.RescaleTangent

/-! # Rescaling with only a projected leading coefficient

Use the actual coefficient at degree I+1 for the integral equation.
Only its projection must agree with the chosen unit, and this is
needed only when the degree is visible. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem project_scaled_endomorphism_at [CoordinateCoefficients]
    (q p D I R S L r s X J B N m b W : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le two q)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw q D))
    (hom : Γ ⊢[PRAAx] coeffHom projectBody q D R S p L r s (pairT p L))
    (kill : Γ ⊢[PRAAx] inst2 projectBody (coeffPower q D R S X I) (pairT p L) ≐ coeffZero p L)
    (norm : Γ ⊢[PRAAx] coeffMul q D R S (coeffUnit q D R S) J ≐ J)
    (inv : Γ ⊢[PRAAx] coeffMul q D R S J B ≐ coeffUnit q D R S)
    (gap : Γ ⊢[PRAAx] jetVanish q D N W (I+m))
    (row : Γ ⊢[PRAAx] lt m N ⟶ scalarVector p L one b ≐ scalarVector p L one B) :
    Γ ⊢[PRAAx] projectJet p L N (scaledEndomorphismAt q D R S N X J m b W) ≐
      jetMonomial p L N m (coeffUnit p L r s) := by
  have expansion := rescaled_tail_coefficient q D R S N X J m I b W hq hD hR norm gap
  refine (projected_kernel_jet _ _ _ _ _ _ _ _ _ _ _ _ _ hp hom kill expansion).eqTrans ?_
  refine jet_map_leading_unit projectBody q D R S p L r s (pairT p L) N m J B b hom inv ?_
  exact .impI ((project_body _ _ _).eqTrans ((row.wk.impE .hyp0).eqTrans (project_body _ _ _).eqSymm))

theorem signed_isogeny_equation_at (q p D I R S d X P J T g : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hq : Γ ⊢[PRAAx] le two q)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw q D))
    (width : Γ ⊢[PRAAx] le two I)
    (fixed : Γ ⊢[PRAAx] coeffMul q D R S (coeffUnit q D R S) P ≐ P)
    (root : Γ ⊢[PRAAx] coeffAdd q D (coeffMul q D R S P J) (coeffPower q D R S X I) ≐ coeffZero q D)
    (start : Γ ⊢[PRAAx] jetVanish q D (succ d) T one)
    (tan : Γ ⊢[PRAAx] entry T one ≐ coeffScale q D p (coeffUnit q D R S))
    (div : Γ ⊢[PRAAx] jetDivisible q D p (succ d) T)
    (supp : Γ ⊢[PRAAx] congruenceSupport q D (succ d) I one T)
    (eq : Γ ⊢[PRAAx] jetRescale q D R S (succ d) P T ≐ evalJet q D R S d (succ d) T g) :
    let N := succ d
    let A := shiftRescale q D R S N X T
    let E := scaledEndomorphismAt q D R S N X J (succ I) (entry g (succ I)) (congruenceTail q D N I g)
    Γ ⊢[PRAAx] isogenyEquation q p D R S d P A E := by
  have sparse := congruence_rescale_divisible q D R S p d (succ d) I P T g (entry g (succ I))
    hq hD hR hd (Common.succ_le_succ hd) width start tan div supp (.impI (.eqRefl _)) eq
  have size : Γ ⊢[PRAAx] I ≐ monus (succ I) one :=
    ((congrMonus (succ_eq_add_one I) (.eqRefl one)).eqTrans (add_monus I one)).eqSymm
  ipra_rw [size] at root using [subst_coeffAdd,subst_coeffPower]
  exact rescale_isogeny_equation q p D I R S d X P J T (succ I) _ _ hd hq hD hR
    (Common.succ_le_succ (le_trans Common.one_le_two width)) fixed root
    (congruence_tail_vanish _ _ _ _ _) start tan sparse

#print axioms project_scaled_endomorphism_at
#print axioms signed_isogeny_equation_at

end LeanProofs.IPRA.Algebra.FiniteSeries
