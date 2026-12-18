import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeFamily

/-! # Combining products of signed prime rows

Each factor has one signed archimedean term and a row of finite fees.
Families may use different multiplicities for the finite fees, but all
products and powers use the same scale and logarithm column. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open GRH.TerminalEmbeddingSource (fees)

variable {Γ : List (Fm PTm 1)} {s : Scale} {m : PTm 1} {H : ZT 1}

structure Family where
  arch : ZB
  finite : ZB
  weight : PTm 2

def Family.archSum (A : Family) (m : PTm 1) := A.arch.sum m (var 0 : PTm 1)

def Family.feeSum (A : Family) (m : PTm 1) := fees A.finite A.weight m

def Family.each (A : Family) (s : Scale) (m : PTm 1) (H : ZT 1) :=
  factors s m A.arch A.finite A.weight H

theorem Family.sum {A : Family} (h : Γ ⊢[PRAAx] A.each s m H) :
    Γ ⊢[PRAAx] bound s (A.archSum m) (A.feeSum m) (ZT.ofNat m*H) :=
  family _ _ _ _ _ _ h

theorem square {a : ZT 1} {A : ZB} (h : Γ ⊢[PRAAx] bound s a A H) :
    Γ ⊢[PRAAx] bound s (ZT.ofNat two*a) (combine A A one) (ZT.ofNat two*H) := by
  have sq := product one h h
  unfold bound at sq ⊢
  ipra_zle zsl sq

#print axioms Family.sum
#print axioms square

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
