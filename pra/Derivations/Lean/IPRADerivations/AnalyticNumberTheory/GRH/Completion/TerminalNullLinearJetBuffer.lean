import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearJetNetwork

/-! Read the rational polynomial W times A^h into a Gaussian coefficient
buffer in descending order, with the requested source horizon. -/

set_option autoImplicit false
set_option maxHeartbeats 1030000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient exponent_inside)
open RationalGaussianEmbedding (embed subst_embed)
open RationalPolynomialPowers (power)
open RationalPolynomialProductGaussianEmbedding (product product_lookup)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def orderBufferData (W A N h J : PTm n) := pairT (pairT W A) (pairT (pairT N h) J)
ipra_subst orderBufferData

def orderBufferBody : PTm 2 :=
  let u := fstT (var 1)
  let v := sndT (var 1)
  let w := fstT v
  embed (orderCoefficient (fstT u) (sndT u) (fstT w) (monus (sndT v) (var 0)) (sndT w))

def orderBuffer (W A N h J : PTm n) :=
  sequence orderBufferBody (succ J) (orderBufferData W A N h J)
ipra_subst orderBuffer

theorem order_buffer_at (W A N h J j : PTm n) (hj : Γ ⊢[PRAAx] le j J) :
    Γ ⊢[PRAAx] exponentCoefficient (orderBuffer W A N h J) J j ≐
      embed (orderCoefficient W A N j h) := by
  refine (exponent_inside _ _ _ hj).eqTrans ?_
  refine (sequence_decode orderBufferBody (Order.lt_succ_of_le (Common.monus_le_self J j))).eqTrans ?_
  have h : Γ ⊢[PRAAx] inst2 orderBufferBody (monus J j) (orderBufferData W A N h J) ≐
      embed (orderCoefficient W A N (monus J (monus J j)) h) := by
    ipra_eval [orderBufferBody,orderBufferData,subst_embed,subst_orderCoefficient]
  refine h.eqTrans ?_
  ipra_rw [Common.monus_monus_of_le hj] using [subst_embed,subst_orderCoefficient]

theorem order_buffer_product (W A N h J j : PTm n) (hj : Γ ⊢[PRAAx] le j J)
    (bound : Γ ⊢[PRAAx] le j (N+h*N)) :
    Γ ⊢[PRAAx] exponentCoefficient (orderBuffer W A N h J) J j ≐
      embed (entry (product W (power A N h) N (h*N)) j) :=
  (order_buffer_at _ _ _ _ _ _ hj).eqTrans
    (RationalGaussianRealPart.embed_congr (product_lookup _ _ _ _ _ bound).eqSymm)

#print axioms order_buffer_at
#print axioms order_buffer_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
