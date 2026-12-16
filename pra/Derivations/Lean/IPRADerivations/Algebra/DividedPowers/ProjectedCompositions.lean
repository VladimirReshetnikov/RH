import IPRADerivations.Algebra.DividedPowers.NullSpeedVanishing

/-! # Compositions of actions with equal multipliers agree in the projection

Let series `f`, `g`, `h`, `e` realize multipliers `r`, `s`, `t`, `w` on the
translated coordinate, with `r·s = t·w`. Both compositions realize that
product (`rescale_action_composition`), so their rows agree modulo `p` below
the precision exponent (`translated_compositions_agree`, by `eval_descent`),
and the compositions of the projected series at any width `I ≤ D` agree row
by row (`projected_width_compositions`). In particular one of them vanishes
below `M` when the other does (`projected_composition_vanish`).

Commutation of two actions is the case `t = s`, `w = r`. The case used for a
ramified prime is `r = s` a square root of `−p` against the multiplications
by `p` and by `−1`. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open Primes (prime)
open HeckeColengthResidueSums (scalarVector)
open Coefficients CoordinateCoefficients PackedMonicCoefficients MonicCoefficients
open OrdinaryRing
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

/-- Two compositions of actions whose multipliers have equal products agree modulo `p` in every
row `m ≤ d < k`. -/
theorem translated_compositions_agree (p k D R S d a r s t w f g h e m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d) (hdk : Γ ⊢[PRAAx] lt d k)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hf : Γ ⊢[PRAAx] jetRescale (pw p k) D R S (succ d) r (translatedCoordinate p k D R S d a) ≐
      evalJet (pw p k) D R S d (succ d) (translatedCoordinate p k D R S d a) f)
    (hg : Γ ⊢[PRAAx] jetRescale (pw p k) D R S (succ d) s (translatedCoordinate p k D R S d a) ≐
      evalJet (pw p k) D R S d (succ d) (translatedCoordinate p k D R S d a) g)
    (hh : Γ ⊢[PRAAx] jetRescale (pw p k) D R S (succ d) t (translatedCoordinate p k D R S d a) ≐
      evalJet (pw p k) D R S d (succ d) (translatedCoordinate p k D R S d a) h)
    (he : Γ ⊢[PRAAx] jetRescale (pw p k) D R S (succ d) w (translatedCoordinate p k D R S d a) ≐
      evalJet (pw p k) D R S d (succ d) (translatedCoordinate p k D R S d a) e)
    (heq : Γ ⊢[PRAAx] coeffMul (pw p k) D R S r s ≐ coeffMul (pw p k) D R S t w)
    (hm : Γ ⊢[PRAAx] le m d) :
    Γ ⊢[PRAAx] scalarVector p D one (coeffMul (pw p k) D R S (coeffUnit (pw p k) D R S)
        (entry (evalJet (pw p k) D R S d (succ d) f g) m)) ≐
      scalarVector p D one (coeffMul (pw p k) D R S (coeffUnit (pw p k) D R S)
        (entry (evalJet (pw p k) D R S d (succ d) h e) m)) := by
  let q := pw p k
  have hq : Γ ⊢[PRAAx] le two q := prime_power_two p k hp (lt_of_le_of_lt (zero_le d) hdk)
  let Y := translatedCoordinate p k D R S d a
  have init := translated_coordinate_initial p k D R S d a hp hq hD hR hd
  have div := translated_coordinate_divisible p k D R S d a hp hq hD hR
  have fix := translated_coordinate_fixed p k D R S d a hq hD hR
  have fg := rescale_action_composition q D R S d Y r s f g hq hD hR init.andE₁ hf hg
  have hw := rescale_action_composition q D R S d Y t w h e hq hD hR init.andE₁ hh he
  have comm : Γ ⊢[PRAAx] evalJet q D R S d (succ d) Y (evalJet q D R S d (succ d) f g) ≐
      evalJet q D R S d (succ d) Y (evalJet q D R S d (succ d) h e) :=
    fg.eqSymm.eqTrans ((jet_rescale_congr _ _ _ _ _ heq (.eqRefl _)).eqTrans hw)
  exact eval_descent p k D R S d Y _ _ m hp hd hdk hD hR init.andE₁ init.andE₂ div fix comm hm

/-- The compositions of the projected series of such actions agree in every row `m ≤ d < k`, at
any width `I ≤ D`. -/
theorem projected_width_compositions (p k D I R S U T d a r s t w f g h e m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d) (hdk : Γ ⊢[PRAAx] lt d k)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hI : Γ ⊢[PRAAx] le one I) (hID : Γ ⊢[PRAAx] le I D) (hU : Γ ⊢[PRAAx] lt U (pw p I))
    (homI : Γ ⊢[PRAAx] coeffHom projectBody (pw p k) D R S p I U T (pairT p I))
    (hf : Γ ⊢[PRAAx] jetRescale (pw p k) D R S (succ d) r (translatedCoordinate p k D R S d a) ≐
      evalJet (pw p k) D R S d (succ d) (translatedCoordinate p k D R S d a) f)
    (hg : Γ ⊢[PRAAx] jetRescale (pw p k) D R S (succ d) s (translatedCoordinate p k D R S d a) ≐
      evalJet (pw p k) D R S d (succ d) (translatedCoordinate p k D R S d a) g)
    (hh : Γ ⊢[PRAAx] jetRescale (pw p k) D R S (succ d) t (translatedCoordinate p k D R S d a) ≐
      evalJet (pw p k) D R S d (succ d) (translatedCoordinate p k D R S d a) h)
    (he : Γ ⊢[PRAAx] jetRescale (pw p k) D R S (succ d) w (translatedCoordinate p k D R S d a) ≐
      evalJet (pw p k) D R S d (succ d) (translatedCoordinate p k D R S d a) e)
    (heq : Γ ⊢[PRAAx] coeffMul (pw p k) D R S r s ≐ coeffMul (pw p k) D R S t w)
    (hm : Γ ⊢[PRAAx] le m d) :
    Γ ⊢[PRAAx] entry (evalJet p I U T d (succ d) (jetMap projectBody (succ d) (pairT p I) f)
        (jetMap projectBody (succ d) (pairT p I) g)) m ≐
      entry (evalJet p I U T d (succ d) (jetMap projectBody (succ d) (pairT p I) h)
        (jetMap projectBody (succ d) (pairT p I) e)) m := by
  let q := pw p k
  let x := pairT p I
  let red := jetMap projectBody (succ d) x
  let ev := evalJet p I U T d (succ d)
  let ū := coeffUnit p I U T
  have h2 := hp.andE₁
  have pos := le_trans Common.one_le_two h2
  have hmN : Γ ⊢[PRAAx] lt m (succ d) := Common.lt_succ_of_le hm
  have tc := translated_compositions_agree p k D R S d a r s t w f g h e m hp hd hdk hD hR hf hg hh he heq hm
  have tcI : Γ ⊢[PRAAx]
      scalarVector p I one (coeffMul q D R S (coeffUnit q D R S)
        (entry (evalJet q D R S d (succ d) f g) m)) ≐
      scalarVector p I one (coeffMul q D R S (coeffUnit q D R S)
        (entry (evalJet q D R S d (succ d) h e) m)) :=
    (shrink_scalar p D I _ pos hID).eqSymm.eqTrans
      ((scalar_vector_one_congr p I tc).eqTrans (shrink_scalar p D I _ pos hID))
  have side : ∀ A B : PTm n, Γ ⊢[PRAAx] coeffMul p I U T ū (entry (ev (red A) (red B)) m) ≐
      scalarVector p I one (coeffMul q D R S (coeffUnit q D R S) (entry (evalJet q D R S d (succ d) A B) m)) :=
    fun A B =>
      (mul_pair_congr _ _ _ _ (.eqRefl _) ((entry_congr
        (jet_map_eval projectBody q D R S p I U T x d (succ d) A B homI).eqSymm (.eqRefl m)).eqTrans
        (jet_map_at projectBody _ _ _ _ hmN))).eqTrans
      ((mul_pair_congr _ _ _ _ homI.andE₂.andE₁.eqSymm (.eqRefl _)).eqTrans
        ((coeff_map_mul projectBody _ _ _ _ _ _ _ _ x _ _ homI).eqSymm.eqTrans (project_body _ _ _)))
  have fixedRow : ∀ X Z : PTm n,
      (Γ ⊢[PRAAx] coeffMul p I U T ū (entry (ev X (red Z)) m) ≐ entry (ev X (red Z)) m) :=
    fun X Z =>
      (jet_act_at _ _ _ _ _ _ _ _ hmN).eqSymm.eqTrans (entry_congr
        ((eval_jet_act _ _ _ _ _ _ _ _ _ h2 hI hU).eqSymm.eqTrans
          (eval_jet_congr _ _ _ _ _ _ (.eqRefl _)
            (projected_width_series_fixed p I U T (succ d) Z h2 hI hU))) (.eqRefl m))
  exact (fixedRow (red f) g).eqSymm.eqTrans
    (((side f g).eqTrans (tcI.eqTrans (side h e).eqSymm)).eqTrans (fixedRow (red h) e))

/-- One of the two compositions of projected series vanishes below `M` when the other does. -/
theorem projected_composition_vanish (p k D I R S U T d a r s t w f g h e M : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d) (hdk : Γ ⊢[PRAAx] lt d k)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hI : Γ ⊢[PRAAx] le one I) (hID : Γ ⊢[PRAAx] le I D) (hU : Γ ⊢[PRAAx] lt U (pw p I))
    (homI : Γ ⊢[PRAAx] coeffHom projectBody (pw p k) D R S p I U T (pairT p I))
    (hf : Γ ⊢[PRAAx] jetRescale (pw p k) D R S (succ d) r (translatedCoordinate p k D R S d a) ≐
      evalJet (pw p k) D R S d (succ d) (translatedCoordinate p k D R S d a) f)
    (hg : Γ ⊢[PRAAx] jetRescale (pw p k) D R S (succ d) s (translatedCoordinate p k D R S d a) ≐
      evalJet (pw p k) D R S d (succ d) (translatedCoordinate p k D R S d a) g)
    (hh : Γ ⊢[PRAAx] jetRescale (pw p k) D R S (succ d) t (translatedCoordinate p k D R S d a) ≐
      evalJet (pw p k) D R S d (succ d) (translatedCoordinate p k D R S d a) h)
    (he : Γ ⊢[PRAAx] jetRescale (pw p k) D R S (succ d) w (translatedCoordinate p k D R S d a) ≐
      evalJet (pw p k) D R S d (succ d) (translatedCoordinate p k D R S d a) e)
    (heq : Γ ⊢[PRAAx] coeffMul (pw p k) D R S r s ≐ coeffMul (pw p k) D R S t w)
    (van : Γ ⊢[PRAAx] jetVanish p I (succ d)
      (evalJet p I U T d (succ d) (jetMap projectBody (succ d) (pairT p I) f)
        (jetMap projectBody (succ d) (pairT p I) g)) M) :
    Γ ⊢[PRAAx] jetVanish p I (succ d)
      (evalJet p I U T d (succ d) (jetMap projectBody (succ d) (pairT p I) h)
        (jetMap projectBody (succ d) (pairT p I) e)) M := by
  unfold jetVanish
  ipra_enter [hj,hlt] with [hp,hd,hdk,hD,hR,hI,hID,hU,homI,hf,hg,hh,he,heq,van] using
    [subst_jetRescale,subst_evalJet,subst_translatedCoordinate,subst_jetMap,subst_inst2,subst_coeffHom,
    subst_pairT,subst_entry,subst_coeffMul,subst_jetVanish,subst_coeffZero,pw,Fermat.subst_prime]
  ipra_scope j sh Δ shifting [p,k,D,I,R,S,U,T,d,a,r,s,t,w,f,g,h,e,M]
  have row := projected_width_compositions p' k' D' I' R' S' U' T' d' a' r' s' t' w' f' g' h' e' j
    hp hd hdk hD hR hI hID hU homI hf hg hh he heq (Common.le_of_lt_succ hj)
  exact row.eqSymm.eqTrans (jet_vanish_at _ _ _ _ _ _ van hj hlt)

#print axioms translated_compositions_agree
#print axioms projected_width_compositions
#print axioms projected_composition_vanish

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
