import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussNumerators

/-! The signed integer correlation is controlled by a single real
weight depending on the difference. Clearing the common denominator
costs 11W per entry. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTable

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul_represents represents_rescale)
open GaussianRationalConjugation (point_represents)
open GaussianRationalMetric (qsub_represents)
open GaussianRootAlgebra (re_sub re_scale re_mul)
open GaussianRationalReciprocal (re_conjugate im_conjugate)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def aligned (q W a c : PTm n) :=
  (realIndex q W a*realIndex q W c+(two*W)*(two*W))+
    (imagIndex q W a*imagIndex q W c+(two*W)*(two*W))

def opposite (q W a c : PTm n) :=
  (realIndex q W a*(two*W)+(two*W)*realIndex q W c)+
    (imagIndex q W a*(two*W)+(two*W)*imagIndex q W c)

theorem compared (q W a b : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hw : Γ ⊢[PRAAx] le one W) (ha : Γ ⊢[PRAAx] lt a q) (hb : Γ ⊢[PRAAx] lt b q) :
    Γ ⊢[PRAAx] le (aligned q W a (rem (a+b) q)+W*(two*W))
      (opposite q W a (rem (a+b) q)+W*realIndex q W b+num 11*W) := by
  have p := qmul_represents _ _ _ _ _ _ hw hw
    (point_represents _ _ _ hw (represents_rounded q W a hw))
    (represents_rounded q W (rem (a+b) q) hw)
  have w := Common.one_le_mul _ _ hw hw
  have r := qsub_represents _ _ _ _ _ w p (represents_rescale _ _ _ W (represents_rounded q W b hw))
  refine upper _ _ _ _ _ _ _ _ w hw (by ipra_le!) r (rounded_correlation q W a b hq hw ha hb) ?_
  simp only [re_sub,re_mul,re_scale,re_conjugate,im_conjugate,real_value,imag_value,
    aligned,opposite,Q.mk_add,Q.mk_mul,map_add,map_mul]
  ring

#print axioms compared

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTable
