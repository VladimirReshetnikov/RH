import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmComparison

/-! # Composing signed logarithm enclosures

The endpoints are integer numerators at a common positive scale.
Multiplication and natural powers accumulate the error additively,
including for ratios smaller than one. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra

structure Enclosure (n : ℕ) where
  num : PTm n
  den : PTm n
  price : ZT n
  error : PTm n

namespace Enclosure

variable {n : ℕ} {Γ : List (Fm PTm n)} {D e : PTm n} {s t : Enclosure n}

def valid (s : Enclosure n) (D : PTm n) :=
  under s.num s.den D s.price ⋏ under s.den s.num D (ZT.ofNat s.error - s.price)

def atPrecision (a b D e : PTm n) : Enclosure n :=
  ⟨a,b,rounded a b (precision D e) D,two⟩

def mul (s t : Enclosure n) : Enclosure n :=
  ⟨s.num*t.num,s.den*t.den,s.price+t.price,s.error+t.error⟩

def pow (s : Enclosure n) (k : PTm n) : Enclosure n :=
  ⟨pw s.num k,pw s.den k,ZT.ofNat k*s.price,k*s.error⟩

theorem of_ratio {a b : PTm n} (hd : Γ ⊢[PRAAx] le one D)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (he : Γ ⊢[PRAAx] le (exponentBound a b) e) :
    Γ ⊢[PRAAx] (atPrecision a b D e).valid D :=
  .andI (under_rounded _ ha hb hd) (rounded_reciprocal ha hb hd he)

theorem valid_mul (hd : Γ ⊢[PRAAx] le one D)
    (hs : Γ ⊢[PRAAx] s.valid D) (ht : Γ ⊢[PRAAx] t.valid D) :
    Γ ⊢[PRAAx] (s.mul t).valid D := by
  refine .andI (product hd hs.andE₁ ht.andE₁) (under_weaken hd (product hd hs.andE₂ ht.andE₂) ?_)
  dsimp only [mul]
  ipra_zle 0

theorem valid_pow (k : PTm n) (hd : Γ ⊢[PRAAx] le one D) (hs : Γ ⊢[PRAAx] s.valid D) :
    Γ ⊢[PRAAx] (s.pow k).valid D := by
  refine .andI (power k hd hs.andE₁) (under_weaken hd (power k hd hs.andE₂) ?_)
  dsimp only [pow]
  ipra_zle 0

theorem price_bound {z : ZT n} (hd : Γ ⊢[PRAAx] le one D)
    (hs : Γ ⊢[PRAAx] s.valid D) (h : Γ ⊢[PRAAx] under s.num s.den D z) :
    Γ ⊢[PRAAx] zle s.price (z + ZT.ofNat s.error) := by
  ipra_zle zsl (under_compare hd h hs.andE₂ (le_refl _))

theorem price_of_ceiling {z : ZT n} (hd : Γ ⊢[PRAAx] le one D)
    (hs : Γ ⊢[PRAAx] s.valid D)
    (h : Γ ⊢[PRAAx] le (s.num*bottom D z) (top D z*s.den)) :
    Γ ⊢[PRAAx] zle s.price (z + ZT.ofNat (succ s.error)) := by
  have cap := rate_order _ _ _ _ hd hs.andE₁.andE₁ (le_congr (.eqRefl _) (mul_comm _ _) h)
  have bound := price_bound hd hs (.andI hs.andE₁.andE₁ cap)
  ipra_zle zsl bound

#print axioms of_ratio
#print axioms valid_mul
#print axioms valid_pow
#print axioms price_bound
#print axioms price_of_ceiling

end Enclosure

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
