import IPRADerivations.Algebra.FiniteSeries.CyclicEvaluation
import IPRADerivations.Algebra.FiniteSeries.LinearRetraction

/-! # Apply a linear return to the program before taking cyclic sums

The moments are images of base vectors, even when the coefficients
multiplying them use the full extension. Linearity over the base
therefore moves the return to each Taylor coefficient. The identity
does not require a root, a prime period or a multiplicative return. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_linear_moments (f g u b c : PTm 2) (q D B T F R S x y N k v z U : PTm n)
    (lin : Γ ⊢[PRAAx] coeffLinear f g q D B T F R S x y)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      jetMap f (Syn.shift N) (Syn.shift x) (inst2 b (var 0) (Syn.shift v)) ≐
        inst2 c (var 0) (Syn.shift z))) :
    Γ ⊢[PRAAx] jetMap g N y (momentSum u c q F R S N k z U) ≐
      momentSum (coeffChain u g) b q D B T N k v (pairT U y) := by
  refine jet_linear_sum f g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lin ?_
  ipra_enter [hi] with [lin] using [subst_coeffLinear,subst_taylorData,subst_pairT]
  have row := rows.allOpen.wk.impE hi
  refine (jet_map_congr g _ _ (moment_body_at _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
  refine Prf.eqTrans ?_ (moment_body_at _ _ _ _ _ _ _ _ _ _).eqSymm
  refine (jet_map_congr g _ _ (jet_act_congr _ _ _ _ _ (.eqRefl _) row.eqSymm)).eqTrans ?_
  exact (jet_linear_act _ _ _ _ _ _ _ _ _ _ _ _ _ _ lin).eqTrans
    (jet_act_congr _ _ _ _ _ (coeff_chain_at _ _ _ _ _).eqSymm (.eqRefl _))

theorem linear_traced_taylor (f g u : PTm 2) (q D B T F R S x y d L t m K a w c U : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f q D B T q F R S x)
    (sca : Γ ⊢[PRAAx] homNatScale f q D q F x)
    (lin : Γ ⊢[PRAAx] coeffLinear f g q D B T F R S x y) :
    Γ ⊢[PRAAx] jetMap g (wordLength d L) y (tracedTaylor u q F R S d L t m K a w c U) ≐
      tracedTaylor (coeffChain u g) q D B T d L t m K a w c (pairT U y) := by
  refine jet_linear_moments f g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lin ?_
  ipra_enter [_hi] with [hom,sca] using
    [subst_coeffHom,subst_homNatScale,subst_wordLength,subst_traceData]
  refine (jet_map_congr f _ _ (trace_power_at _ _ _ _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
  exact (map_initial_coordinates _ _ _ _ _ _ _ _ _ _ _ _ _ hom sca).eqTrans
    (trace_power_at _ _ _ _ _ _ _ _ _ _ _ _ _).eqSymm

theorem linear_traced_sum (f g u : PTm 2) (q D B T F R S x y d L t m K a w l U : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f q D B T q F R S x)
    (sca : Γ ⊢[PRAAx] homNatScale f q D q F x)
    (lin : Γ ⊢[PRAAx] coeffLinear f g q D B T F R S x y)
    (back : Γ ⊢[PRAAx] homScale g q F q D y l l) :
    Γ ⊢[PRAAx] jetMap g (wordLength d L) y (tracedSum u q F R S d L t m K a w l U) ≐
      tracedSum (coeffChain u g) q D B T d L t m K a w l (pairT U y) := by
  refine (jet_map_scale _ _ _ _ _ _ _ _ _ back).eqTrans ?_
  refine jet_scale_congr _ _ _ (.eqRefl _) ?_
  refine jet_linear_sum f g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lin ?_
  ipra_enter [_hc] with [hom,sca,lin] using
    [subst_coeffHom,subst_homNatScale,subst_coeffLinear,subst_wordLength,subst_traceData,subst_pairT]
  refine (jet_map_congr g _ _ (trace_taylor_at _ _ _ _ _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
  exact (linear_traced_taylor f g u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hom sca lin).eqTrans
    (trace_taylor_at _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqSymm

theorem observed_linear_trace [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients]
    (f g u : PTm 2) (q D B T F R S Z d L t m K a w l x y U : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hm : Γ ⊢[PRAAx] le two m) (hL : Γ ⊢[PRAAx] le L (t*w))
    (hz : Γ ⊢[PRAAx] separatedPowers q F R S Z m)
    (split : Γ ⊢[PRAAx] splitCoeffMap f g q D B T F R S x y)
    (lin : Γ ⊢[PRAAx] coeffLinear f g q D B T F R S x y)
    (sca : Γ ⊢[PRAAx] homNatScale f q D q F x) :
    let P := copyMatrix q F t m w (fourierTable q F R S t m Z K a)
    let W := copyWeights m w (constantWeights m l)
    Γ ⊢[PRAAx] observedSum g u q F R S d L P (w*m) W y U ≐
      tracedSum (coeffChain u g) q D B T d L t m K a w l (pairT U y) := by
  intro P W
  have eq := cyclic_evaluation u q F R S Z d L t m K a w l U
    hq split.andE₁ split.andE₂.andE₁ hm hL hz
  refine (jet_map_congr g (wordLength d L) y eq).eqTrans ?_
  exact linear_traced_sum f g u q D B T F R S x y d L t m K a w l U
    split.andE₂.andE₂.andE₁ sca lin (hom_nat_scale_at _ _ _ _ _ _ l split.andE₂.andE₂.andE₂.andE₂)

#print axioms observed_linear_trace
#print axioms jet_linear_moments
#print axioms linear_traced_taylor
#print axioms linear_traced_sum

end LeanProofs.IPRA.Algebra.FiniteSeries
