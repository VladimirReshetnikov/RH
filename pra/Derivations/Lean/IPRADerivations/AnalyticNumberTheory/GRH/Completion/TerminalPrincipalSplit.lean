import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalPlaces

/-! At a split prime every multiplicity vanishes. This removes both
positive rows at once, without any hypotheses on the place weights. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open SignedGammaWindowSelection.Grid (scalarAt)
open Products (fact)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalGainPrice (at_variable)
open TerminalOriginalPrimeLoss (smallNonsplit liftMultiplier ordinary_at small_zero_at_cutoff)
open LeanProofs.IPRA.AnalyticNumberTheory.CoprimePairs (gcd_self_two)
open LeanProofs.IPRA.DiophantineNumberTheory.GcdNormalize (congrGcd)
open TerminalOriginalPrimeGainSum (data subst_data placeData subst_placeData powerBody localSum
  power_term_at aBody a_body_at totalBody total_body_at)
open TerminalOriginalPrimeGain (gainRow)
open TerminalLocalPrimeGain (multiplicity)
open TerminalModelPrimes (kind)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem split_multiplicity (d p e : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (split : Γ ⊢[PRAAx] neg (inst2 quadP p d ≐ zero)) :
    Γ ⊢[PRAAx] multiplicity d p e ≐ zero := by
  have pos := OrderTactics.one_le_of_ne_zero split
  ipra_cases (eq_or_ne (multiplicity d p e) zero) as [off,live] with [hp,pos]
  · exact off
  have quad := qc_quad_split (Γ := neg (multiplicity d p e ≐ zero) :: Γ) p d
  have sum := le_congr quad.eqSymm (.eqRefl _) (Common.eqb_le_one _ _)
  ipra_cases (kind d p e live) as [ram,odd] with [hp,pos,quad,sum]
  · have bit := (Common.congrEqb (congrGcd (.eqRefl p) ram.eqSymm) (.eqRefl one)).eqTrans
      (gcd_self_two hp)
    have h := le_trans pos (le_congr (.eqRefl _) (quad.eqTrans bit) (le_add_right _ _))
    exact le_lt_absurd _ h (le_refl one)
  have h : (inst2 quadM p d ≐ one ⋏ par e ≐ one) ::
      neg (multiplicity d p e ≐ zero) :: Γ ⊢[PRAAx] le two one := by
    ipra_le sl pos + sl sum with natEq odd.andE₁
  exact le_lt_absurd _ h (le_refl two)

theorem split_sum (d p Q places x N b Y τ : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (split : Γ ⊢[PRAAx] neg (inst2 quadP p d ≐ zero)) :
    Γ ⊢[PRAAx] localSum N (data d p Q places x N b) Y τ ≐ zero := by
  refine sum_zero_of_all powerBody _ ?_ _
  ipra_enter with [hp,split] using [subst_inst2,subst_data,subst_placeData]
  ipra_scope e sh Δ shifting [d,p,Q,places,x,N,b,Y,τ]
  have off := split_multiplicity d' p' e hp split
  exact (power_term_at (Γ := Δ) d' p' e Q' places' x' N' b' Y' τ').eqTrans (mul_eq_zero_of_left off)

theorem split_class (d p q Q places x N b : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (split : Γ ⊢[PRAAx] neg (inst2 quadP p d ≐ zero)) :
    Γ ⊢[PRAAx] ap2 (sumF aBody) Q (pairT (data d p Q places x N b) (pairT q (x*b))) ≐ zero := by
  refine sum_zero_of_all aBody _ ?_ _
  ipra_enter with [hp,split] using [subst_inst2,subst_data,subst_placeData]
  ipra_scope τ sh Δ shifting [d,p,q,Q,places,x,N,b]
  have off := split_sum d' p' Q' places' x' N' b' (x'*b') τ hp split
  exact (a_body_at (Γ := Δ) d' p' q' Q' places' x' N' b' τ).eqTrans (mul_eq_zero_of_right off)

theorem split_units (d p Q places x N b : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (split : Γ ⊢[PRAAx] neg (inst2 quadP p d ≐ zero)) :
    Γ ⊢[PRAAx] ap2 (sumF totalBody) Q (data d p Q places x N b) ≐ zero := by
  refine sum_zero_of_all totalBody _ ?_ _
  ipra_enter with [hp,split] using [subst_inst2,subst_data,subst_placeData]
  ipra_scope τ sh Δ shifting [d,p,Q,places,x,N,b]
  exact (total_body_at (Γ := Δ) d' p' Q' places' x' N' b' τ).eqTrans
      (mul_eq_zero_of_right (split_sum d' p' Q' places' x' N' b' _ τ hp split))

theorem zero_at_split (z : SourceData) (p y : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (split : Γ ⊢[PRAAx] neg (inst2 quadP p (scalarAt z.twist y) ≐ zero)) :
    Γ ⊢[PRAAx] inst2 (principal z) p y ≐ zero ⋏ inst2 (units z) p y ≐ zero := by
  rw [principal_at,units_at]
  exact .andI (split_class _ _ _ _ _ _ _ _ hp split) (split_units _ _ _ _ _ _ _ hp split)

#print axioms split_multiplicity
#print axioms split_sum
#print axioms split_class
#print axioms split_units
#print axioms zero_at_split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
