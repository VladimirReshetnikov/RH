import IPRADerivations.Algebra.FiniteSeries.PackedTrace
import IPRADerivations.Algebra.FiniteSeries.UnitReindex
import IPRADerivations.Algebra.FiniteSeries.JetMap
import IPRADerivations.Algebra.FiniteSeries.ProductNormalization
import IPRADerivations.Algebra.FiniteSeries.ProductSplit
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.NonzeroResidue

/-! # Descending an orbit product of prime period

Suppose one polynomial table specializes to the orbit product for
each nonidentity power of a separated root of prime period m.
Each resulting entry is scalar, provided that
m−1 is invertible. No invariance of individual factors is required. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (prime_inverse_of_lt)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_product_entry_normalized (f : PTm 2) (q F R S N t x i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] coeffScale q F one (entry (jetProduct f q F R S N t x) i) ≐
      entry (jetProduct f q F R S N t x) i := by
  have e := (entry_congr (jet_product_unit f q F R S N t x hq hF hR).eqSymm (.eqRefl i)).eqTrans
    (jet_mul_at _ _ _ _ _ _ _ _ hi)
  exact (scalar_right_congr _ _ _ e).eqTrans
    ((cauchy_scale_one _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans e.eqSymm)

theorem jet_product_trace [ModularCoefficients] (f : PTm 2) (q F R S N m x Z A t u i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hz : Γ ⊢[PRAAx] separatedPowers q F R S Z (succ t))
    (inv : Γ ⊢[PRAAx] rem (t*u) q ≐ one) (hi : Γ ⊢[PRAAx] lt i N)
    (same : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      jetMap packedEvalBody (Syn.shift N) (packedEvalData (Syn.shift q) (Syn.shift F)
        (Syn.shift R) (Syn.shift S)
        (coeffPower (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift Z) (succ (var 0)))
        (succ (Syn.shift t))) (Syn.shift A) ≐
        jetProduct f (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
          (Syn.shift N) (Syn.shift m) (Syn.shift x))) :
    Γ ⊢[PRAAx] entry (jetProduct f q F R S N m x) i ≐
      coeffScale q F (traceScalar q t u (entry A i)) (coeffUnit q F R S) := by
  refine (jet_product_entry_normalized _ _ _ _ _ _ _ _ _ hq hF hR hi).eqSymm.eqTrans ?_
  refine packed_trace_descent q F R S Z _ t u _ hq hF hR hz inv ?_
  ipra_enter [ha] with [hi] using [subst_entry]
  exact (jet_map_at _ _ _ _ _ hi).eqSymm.eqTrans (entry_congr (same.allOpen.wk.impE ha) (.eqRefl _))

theorem orbit_product_prime (f : PTm 2) (q F R S N m Z a x : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] prime m) (ha : Γ ⊢[PRAAx] le one a) (ltm : Γ ⊢[PRAAx] lt a m)
    (root : Γ ⊢[PRAAx] coeffPower q F R S Z m ≐ coeffUnit q F R S) :
    Γ ⊢[PRAAx] orbitProduct f q F R S N m (coeffPower q F R S Z a) x ≐
      orbitProduct f q F R S N m Z x :=
  orbit_product_power _ _ _ _ _ _ _ _ _ _ _ hq hF hR hm.andE₁ (prime_inverse_of_lt hm ha ltm) root

def orbitImages (f : PTm 2) (q F R S N t Z A x : PTm n) :=
  let m := succ (Syn.shift t)
  let W := coeffPower (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift Z) (succ (var 0))
  Fm.all (lt (var 0) (Syn.shift t) ⟶
    jetMap packedEvalBody (Syn.shift N)
      (packedEvalData (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) W m) (Syn.shift A) ≐
    orbitProduct f (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N) m W (Syn.shift x))
omit [Coefficients] in
ipra_subst orbitImages [subst_coeffPower,subst_jetMap,subst_packedEvalData,subst_orbitProduct,
  Syn.subst_shift,Syn.shift_subst]

theorem orbit_product_descent [ModularCoefficients] (f : PTm 2) (q F R S N t Z A x u i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] prime (succ t)) (hz : Γ ⊢[PRAAx] separatedPowers q F R S Z (succ t))
    (inv : Γ ⊢[PRAAx] rem (t*u) q ≐ one) (hi : Γ ⊢[PRAAx] lt i N)
    (images : Γ ⊢[PRAAx] orbitImages f q F R S N t Z A x) :
    Γ ⊢[PRAAx] entry (orbitProduct f q F R S N (succ t) Z x) i ≐
      coeffScale q F (traceScalar q t u (entry A i)) (coeffUnit q F R S) := by
  refine jet_product_trace _ _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR hz inv hi ?_
  unfold orbitImages at images
  ipra_enter [ha] with [hq,hF,hR,hm,hz] using
    [subst_prime,subst_separatedPowers,subst_jetProduct,subst_orbitProductData,pw]
  refine (images.allOpen.wk.impE ha).eqTrans ?_
  exact orbit_product_prime _ _ _ _ _ _ _ _ _ _ hq hF hR hm (Common.one_le_succ _)
    (Common.succ_le_succ ha) hz.andE₁

#print axioms jet_product_entry_normalized
#print axioms jet_product_trace
#print axioms orbit_product_prime
#print axioms orbit_product_descent

end LeanProofs.IPRA.Algebra.FiniteSeries
