import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalStagedShortCovolumeComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalSourceNativeProjectedCovolume
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalSourceGroupScaleBound

/-!
# The projected covolume at a cleared exponent

`TerminalSourceNativeProjectedCovolume.source_projected_covolume_at_native_scale` bounds the named
determinant of the Gram matrix of the projected packet by the staged exponential
`expF f` at `volumeData k finalRadius finalData`, for any name `f` of the final per-column exponent.
`TerminalStagedShortCovolumeComparison.short_volume_order_of_stage` reads a staged bound at the constant
name of a rational `a/Dc` as a bound by the signed exponential of any `b/Dc` with `k·a ≤ b`. No theorem
composed them. This module does, at

    f := constantF,   finalData := embed (normalize fin Dc),   finalRadius := U constantF finalData,

for an arbitrary signed numerator `fin`, an arbitrary positive denominator `Dc`, arbitrary terms and an
arbitrary context:

* `projectedVolume a`, `projectedPoint …`: the named real (the determinant observer of the projected
  coordinate tables with unit weights) and its datum. By
  `TerminalSourceProjectedCovolume.source_projected_determinant_sample_at` its sample at precision `p`
  is the determinant of the Gram matrix of `stackedRows F (projectedCoordinates P c N k q) c b N k`,
  with `P` the packet `a` read at the clock `p + sourceClock`;
* `projected_volume_order`: `projectedVolume(projectedPoint) ≤ exp(total/Dc)` for every `total` with
  `k·fin ≤ total`. The regularity of the determinant name, which the staged reading needs, is derived
  from the packet bounds. The input `1 ≤ G` and the named group bound `log G ≤ exp(32·log X)` of the
  native theorem are derived by `TerminalSourceGroupScaleBound.chosen_group_log_bound` from the count
  `G = C₀^fl · C₁^fl`, the matrix counts `Cᵢ ≤ pᵢ^((rk·tw)²)` and one scale inequality;
* `final_readback_of_fixed`: when the numerators of the final exponent do not depend on the precision,
  the readback `finalReadback` holds with no hypothesis.

The hypotheses of `projected_volume_order` are those of the native theorem at `f := constantF`, each a
named formula below: the finite chain caps `chainCaps`, the packet bounds `packetBounds` and
`packetDistances`, the exponent readbacks `chainReadback`, `finalReadback`, the loss estimate
`nativeLoss`, the class count `classCount`, the group scale `groupScale`, the group and matrix counts,
the bound on the filling entries, the regularity and reality of the chain exponent name, the positivity
side conditions, and the budget `k·fin ≤ total`. None of them is proved here.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ShortSideCapNative

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianBoundedIntegerExponentialStages (expF)
open GaussianCoefficientNameBounds (unit)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianNameBounds (U)
open GaussianNamedPositiveExponentialOrder (realOrder)
open GaussianNaturalScaleProductName (productF productData)
open GaussianPositiveRationalLogarithm (logF)
open GaussianRadiusExponentialName (input data nameF)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianSignedNameExponentialOrder (realSamples)
open RationalGaussianEmbedding (embed subst_embed)
open RationalIntegerNormalization (normalize subst_normalize)
open TerminalRowGramVariation (entriesBounded unit_weights_bounded)
open TerminalSourceGroupScaleBound (groupExponent chosen_group_log_bound chosen_group_order_bound)
open TerminalSourceNativeProjectedCovolume (source_projected_covolume_at_native_scale)
open TerminalSourceProjectedCoordinateVariation
  (projectionObserverF projectionObserverData projectionPacketBounds projectionPacketDistances
    projection_observer_inputs)
open TerminalSourceProjectedCovolume (finiteChainCaps)
open TerminalSourceProjectionScale (powerData)
open TerminalSourceShortExponent (intermediate final gainBudget lossEnvelope)
open TerminalSourceShortObserver (tables rowData sourceClock stacked_observations)
open TerminalStagedShortCovolumeComparison (short_volume_order_of_stage)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "unitWeight" => (one : PTm 2)
local notation "logData" => GaussianPositiveRationalLogarithm.data
local notation "logRadius" => GaussianPositiveRationalLogarithm.radius
local notation "originalExp" => GaussianSignedRealExponentialOrder.expF
local notation "originalData" => GaussianRealExponentialPositiveRepresentative.originalData

/-! ## The named real -/

/-- The named squared covolume of the projected packet `a`: the determinant observer of the stacked
filling rows of the projected class-coordinate tables, with unit weights. -/
def projectedVolume (a : PR 2) : PR 2 :=
  TerminalWeightedGramObserver.nameF (tables (projectionObserverF a)) unitWeight

/-- The datum at which `projectedVolume a` is read: `b·c` rows, `k` columns, the clock that pays the
variation of the determinant, and the filling matrix `F` with the packet datum `z`. -/
def projectedPoint (F c b N k q S R A B z : PTm n) : PTm n :=
  TerminalWeightedGramObserver.data (b*c) k zero (sourceClock b c N k S (q*(R*q)) (q*(A*q+R*B)))
    (rowData F c b N k (projectionObserverData c N k q z))

/-! ## The hypotheses of the native theorem, named -/

/-- **Finite chain caps** (package A1). For every selected column `j < k` and every precision, the
packet read at the determinant clock satisfies the finite chain certificate: its group coefficients
are bounded by `q` and the squared norms of its chain inputs are at most the sample of
`exp(g(y))` plus the error `E`. This is the size estimate (seesaw) of the source proof for the lifted
columns. -/
def chainCaps (a g : PR 2) (F c b N k q S R A B z radius y E : PTm n) : Fm PTm n :=
  finiteChainCaps a g F c b N k q (sourceClock b c N k S (q*(R*q)) (q*(A*q+R*B))) z radius y E

/-- **Packet bounds** (package A1), in the context of one precision variable: the Weyl inputs of the
packet are bounded by `R` and its scaled group coefficients by `q`, in every class and column. -/
def packetBounds (a : PR 2) (c N k q R z : PTm n) : Fm PTm (n+1) :=
  projectionPacketBounds (ap2 a (var 0) (Syn.shift z)) (Syn.shift c) (Syn.shift N) (Syn.shift k)
    (Syn.shift q) (Syn.shift R)

/-- **Packet regularity** (package A1), in the context of two precision variables: the inputs and the
coefficients of the packet at two precisions differ by at most `A`, `B` times the sum of the two unit
errors. -/
def packetDistances (a : PR 2) (c N k q A B z : PTm n) : Fm PTm (n+1+1) :=
  projectionPacketDistances (ap2 a (var 1) (Syn.shift (Syn.shift z)))
    (ap2 a (var 0) (Syn.shift (Syn.shift z))) (Syn.shift (Syn.shift c)) (Syn.shift (Syn.shift N))
    (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift q))
    (Syn.shift (Syn.shift A)*(unit (var 1)+unit (var 0)))
    (Syn.shift (Syn.shift B)*(unit (var 1)+unit (var 0))) (unit (var 1)*unit (var 0))

/-- **Chain exponent readback** (package A1), in the context of one precision variable `p`: the sample
of the chain exponent name `g` at the exponent clock of `p` is the rational
`(main − remainder + 2·gain + 2·err)/D`, the intermediate exponent with no projection charge. -/
def chainReadback (g : PR 2) (y : PTm n) (main remainder gain err : ZT (n+1)) (D : PTm (n+1)) :
    Fm PTm (n+1) :=
  ap2 g (GaussianFastValueCut.exponent two (var 0)) (Syn.shift y) ≐
    embed (normalize (intermediate main remainder gain err (ZT.ofNat zero)) D)

/-- **Final exponent readback** (package A2), in the context of one precision variable: the fixed
rational `fin/Dc` is, at every precision, the final exponent
`(main − remainder + loss + 2·(gain − err − bNum))/D` of the source proof. -/
def finalReadback (fin : ZT n) (Dc : PTm n) (main remainder gain err bNum loss : ZT (n+1))
    (D : PTm (n+1)) : Fm PTm (n+1) :=
  ap2 constantF (var 0) (Syn.shift (embed (normalize fin Dc))) ≐
    embed (normalize (final main remainder gain err bNum loss) D)

/-- **Loss estimate** (package A2), in the context of one precision variable `p`: the loss cost
`X^99·D + 4·err + 2·bNum` is at most `loss`, up to `allowance·D` unit errors at precision `p`. The
projection charge `X^99·D` is the native-scale charge that pays the class count and the group order. -/
def nativeLoss (X allowance : PTm n) (err bNum loss : ZT (n+1)) (D : PTm (n+1)) : Fm PTm (n+1) :=
  lossEnvelope err bNum (ZT.ofNat (pw (Syn.shift X) (num 99)*D)) loss (Syn.shift allowance)
    (unit (var 0)) D

/-- **Class count** (package A2). `c ≤ exp(X^30)` as named reals: the number of target classes is
below the native class charge. -/
def classCount (X c : PTm n) : Fm PTm n :=
  realOrder constantF (nameF constantF) (naturalPoint c)
    (data (U constantF (naturalPoint (pw X (num 30)))) (naturalPoint (pw X (num 30))))

/-- **Group scale** (package A2). `(rk·tw)²·fl · log(p₀·p₁) ≤ exp(32·log X)` as named reals: the
logarithm of the number of square matrices of rank `rk·tw` over the two primes, at `fl` places each,
is below the native group charge. -/
def groupScale (X p₀ p₁ rk tw fl : PTm n) : Fm PTm n :=
  realOrder (productF logF) (expF logF)
    (productData logF (groupExponent rk tw fl) (logData (p₀*p₁) one))
    (powerData (num 32) (logRadius X one) (logData X one))

/-! ## The composition -/

/-- **The projected covolume at a cleared exponent.** The named determinant of the projected packet is
at most `exp(total/Dc)`, for every signed numerator `total` with `k·fin ≤ total`, where `fin/Dc` is the
final per-column exponent. -/
theorem projected_volume_order (a g : PR 2)
    (F c b N k q S R A B z radius y E X G allowance Dc p₀ p₁ rk tw fl C₀ C₁ : PTm n)
    (fin total : ZT n) (main remainder gain err bNum loss : ZT (n+1)) (D : PTm (n+1))
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c) (hq : Γ ⊢[PRAAx] le one q)
    (hX : Γ ⊢[PRAAx] le two X) (hDc : Γ ⊢[PRAAx] le one Dc)
    (hp₀ : Γ ⊢[PRAAx] le one p₀) (hp₁ : Γ ⊢[PRAAx] le one p₁)
    (divides : Γ ⊢[PRAAx] dvd q G)
    (read : Γ ⊢[PRAAx] G ≐ pw C₀ fl*pw C₁ fl)
    (firstPresent : Γ ⊢[PRAAx] le one C₀) (secondPresent : Γ ⊢[PRAAx] le one C₁)
    (firstMatrices : Γ ⊢[PRAAx] le C₀ (pw p₀ ((rk*tw)*(rk*tw))))
    (secondMatrices : Γ ⊢[PRAAx] le C₁ (pw p₁ ((rk*tw)*(rk*tw))))
    (scale : Γ ⊢[PRAAx] groupScale X p₀ p₁ rk tw fl)
    (count : Γ ⊢[PRAAx] classCount X c)
    (hf : Γ ⊢[PRAAx] entriesBounded F b N S)
    (hg : Γ ⊢[PRAAx] input g radius y) (gr : Γ ⊢[PRAAx] realSamples g y)
    (den : Γ.map Fm.shift ⊢[PRAAx] le one D)
    (chain : Γ.map Fm.shift ⊢[PRAAx] chainReadback g y main remainder gain err D)
    (target : Γ.map Fm.shift ⊢[PRAAx] finalReadback fin Dc main remainder gain err bNum loss D)
    (lossBound : Γ.map Fm.shift ⊢[PRAAx] nativeLoss X allowance err bNum loss D)
    (bound : Γ.map Fm.shift ⊢[PRAAx] packetBounds a c N k q R z)
    (error : (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] packetDistances a c N k q A B z)
    (finite : Γ ⊢[PRAAx] chainCaps a g F c b N k q S R A B z radius y E)
    (budget : Γ ⊢[PRAAx] zle (ZT.ofNat k*fin) total) :
    Γ ⊢[PRAAx] realOrder (projectedVolume a) originalExp (projectedPoint F c b N k q S R A B z)
      (originalData (normalize total Dc)) := by
  let a' := projectionObserverF a
  let z' := projectionObserverData c N k q z
  let qf := embed (normalize fin Dc)
  have groups := chosen_group_order_bound G p₀ p₁ rk tw fl C₀ C₁ read firstPresent secondPresent
    firstMatrices secondMatrices
  have groupBound := chosen_group_log_bound X G p₀ p₁ rk tw fl C₀ C₁
    (le_trans (Common.one_le_succ one) hX) hp₀ hp₁ read firstPresent secondPresent firstMatrices
    secondMatrices scale
  have finalInput : Γ ⊢[PRAAx] input constantF (U constantF qf) qf :=
    GaussianGammaFiniteApproximantName.exponential_input constantF qf (constant_regular qf)
  have native := source_projected_covolume_at_native_scale a g constantF F c b N k q S R A B z radius
    y E X G (U constantF qf) qf allowance main remainder gain err bNum loss D hb hc hq groups.andE₁
    divides hX hf hg gr groupBound count finalInput den chain target lossBound bound error finite
  have observations := projection_observer_inputs a c N k q R A B z bound error
  have rows := stacked_observations a' F c b N k S (q*(R*q)) (q*(A*q+R*B)) z' hb hf observations.1
    observations.2
  have reg := TerminalWeightedGramObserver.name_regular (tables a') unitWeight (b*c) k zero
    (N*(S*(q*(R*q)))) one (N*(S*(q*(A*q+R*B)))) (rowData F c b N k z') rows.andE₁ rows.andE₂
    (unit_weights_bounded _ _)
  exact short_volume_order_of_stage (projectedVolume a) (projectedPoint F c b N k q S R A B z) Dc k
    fin total hDc reg budget native.andE₂

/-! ## Numerators that do not depend on the precision -/

/-- A signed term read in the context of one more variable. -/
def raise (u : ZT n) : ZT (n+1) := u.subst (fun j => var j.succ)

/-- For numerators and a denominator that do not depend on the precision, the final exponent readback
holds at `fin := final main remainder gain err bNum loss`: the constant name returns its datum. -/
theorem final_readback_of_fixed (Dc : PTm n) (main remainder gain err bNum loss : ZT n) :
    Γ.map Fm.shift ⊢[PRAAx] finalReadback (final main remainder gain err bNum loss) Dc
      (raise main) (raise remainder) (raise gain) (raise err) (raise bNum) (raise loss)
      (Syn.shift Dc) := by
  have h := constant_at (Γ := Γ.map Fm.shift) (var 0)
    (Syn.shift (embed (normalize (final main remainder gain err bNum loss) Dc)))
  simpa only [finalReadback, raise, Syn.shift, subst_embed, subst_normalize, final, gainBudget,
    ZT.subst_add, ZT.subst_sub] using h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ShortSideCapNative
