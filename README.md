# RewardHypothesis

## Order representation

- □ Set and relation $(X, \succeq)$
- ★ Order representation: $x \succeq y \iff f(x) \geq f(y)$
- ▷ Axioms
  - Completeness: $\forall x, y \in X,\ x \succeq y \vee y \succeq x$
  - Transitivity: $x \succeq y \wedge y \succeq z \Rightarrow x \succeq z$
  - Debreu separability: $(X/{\sim}, \succ_Q)$ order separable ($\exists D \subseteq X/{\sim}$ countable and dense)
- ◆ Debreu–Fishburn theorem: Completeness + Transitivity + Debreu separability $\iff$ $\exists$ order representation

### Structure of [`Fishburn.lean`](RewardHypothesis/Fishburn.lean)

<pre>
namespace OrdinalRep
│
├─ section Preferences — ## Preference relations
│   ├─ ### Definitions relating to ≽
│   │     □ <b>Relation</b>, Strict, Indiff, IndiffStrict (+ notations ≽ ≻ ∼ ∼ₛ), indiff_symm
│   ├─ ### Representing ≽ by a function
│   │     ★ <b>OrdinalConsistent</b>, OrdinalConsistentStrict
│   ├─ ### Ordinal axioms
│   │     ▷ <b>Completeness</b>, ▷ <b>Transitivity</b>, Ordinal
│   └─ ### Lemmas from the ordinal axioms
│         indiff_transitivity, highest_element, lowest_element
│
├─ section StrictPreferences — ## Strict preferences
│   ├─ ### Axioms for ≻
│   │     Asymmetry, NegativeTransitivity, WeakOrder
│   └─ ### Relating ≽ and ≻
│         indiff_iff_indiffStrict, weakOrder_of_ordinal,
│         ordinal_iff_weakOrder_of_completeness,
│         ordinalConsistentStrict_of_ordinalConsistent,
│         ordinalConsistent_iff_ordinalConsistentStrict_of_completeness
│
├─ section Quotient — ## The quotient X/∼
│   ├─ ### Quotient, relation and lifted function
│   │     IndiffQuot, IndiffQuotRel, liftQuot
│   └─ ### Order separability
│         OrderDense, ▷ <b>OrderSeparable</b>
│
├─ section Fishburn — ## Fishburn's theorem
│   ├─ ### Lemmas
│   │   ├─ #### Lemmas on the quotient
│   │   │     indiffQuotRel_total, indiffQuotRel_trans, indiffQuotRel_weakOrder
│   │   ├─ #### Lemmas on the lifted function
│   │   │     liftQuot_ordinalConsistentStrict, liftQuot_eq_iff
│   │   ├─ #### Interval lemma
│   │   │     interval_endpoint_inside_of_intersection
│   │   └─ #### Countable representation theorem
│   │         countable_representation_theorem
│   └─ ### Proof
│       ├─ #### Forward direction
│       │     exists_ordinalConsistentStrict_of_orderSeparable
│       ├─ #### Backward direction
│       │     weakOrder_of_ordinalConsistentStrict,
│       │     orderSeparable_of_ordinalConsistentStrict
│       └─ #### Fishburn's theorem
│             fishburn_theorem
│
└─ section Ordinal — ## The ordinal theorem
      ◆ <b>ordinal_theorem</b>
</pre>

## Expected utility

- □ Mixture space and relation $(X, \succeq, p)$
- ★ Expected utility: order representation + $f(\sum_i p_i x_i) = \sum_i p_i f(x_i)$
- ▷ Axioms
  - Independence: $\forall p \in (0,1],\ x \succeq y \iff px + (1-p)z \succeq py + (1-p)z$
  - Continuity: $x \succeq y \wedge y \succeq z \Rightarrow \exists p \in [0,1],\ px + (1-p)z \sim y$
- ◆ vNM theorem: Completeness + Transitivity + Independence + Continuity $\iff$ $\exists$ expected utility

### Structure of [`vNM.lean`](RewardHypothesis/vNM.lean)

<pre>
namespace Utility
│
├─ section MixtureSpaces — ## Mixture spaces
│   ├─ ### Lemmas for the mixture space (on [0, 1])
│   │     comm_mem_Icc, assoc_mem_Icc, assoc_of_mix_mem_Icc
│   ├─ ### Mixture spaces and the p-mixture operation
│   │     IntervalType, □ <b>MixSpace</b> (+ notation x +[p] y)
│   └─ ### Derived properties of the mixture operation
│         mix_zero, mix_idem, associativity_of_mixtures
│
├─ section ExpectedUtility — ## Expected utility and the vNM axioms
│   ├─ ### Expected utility functions
│   │     PLinear, ★ <b>UtilityFunction</b>
│   └─ ### The vNM axioms
│         ▷ <b>Independence</b>, ▷ <b>Continuity</b>, VNMAxioms
│
├─ section VNM — ## The vNM theorem
│   ├─ ### Lemmas for the proof of the vNM theorem
│   │   ├─ #### Consequences of independence
│   │   │     full_indep_of_indep_of_comp, full_indiff_indep, full_indiff_interior,
│   │   │     full_partial_interior, partial_interior, strict_interior,
│   │   │     strict_p_consistency
│   │   ├─ #### Consequences of continuity
│   │   │     unique_continuity_strict, unique_continuity
│   │   ├─ #### Substitution
│   │   │     strict_substitution, linear_substitution
│   │   └─ #### Structures needed for the proof of the vNM theorem
│   │         S, μType, MType, uType
│   └─ ### Proof
│       ├─ #### Forward direction
│       │     exists_utility_of_vNMAxioms
│       ├─ #### Backward direction
│       │     vNMAxioms_of_utility
│       └─ #### The vNM theorem
│             ◆ <b>vNM_theorem</b>
│
└─ section Uniqueness — ## Uniqueness of the utility function
      utility_gen, utility_unique, utility_offset
</pre>

## Reward function

- □ Concatenable mixture space and relation $(X, \succeq, p, \cdot_T)$
- ★ Reward function: expected utility + $\exists \gamma : T \rightarrow [0,1],\ f(t \cdot_T x) = f(t) + \gamma(t) f(x) \wedge f(\epsilon) = 0$
- ▷ Axioms
  - $\gamma$-indifference: $\exists \gamma : T \rightarrow [0,1],\ \frac{1}{\gamma(t) + 1}(t \cdot_T x) + \left(1 - \frac{1}{\gamma(t) + 1}\right)y \sim \frac{1}{\gamma(t) + 1}(t \cdot_T y) + \left(1 - \frac{1}{\gamma(t) + 1}\right)x$
- ◆ Markov reward theorem: Completeness + Transitivity + Independence + Continuity + $\gamma$-indifference $\iff$ $\exists$ reward function

### Structure of [`Reward.lean`](RewardHypothesis/Reward.lean)

<pre>
namespace Reward
│
├─ section ConcatMixSpace — ## Concatenable mixture spaces
│     UniType, □ <b>ConcatMixSpace</b> (+ notation t ⊕ x)
│
├─ section RewardFunctions — ## Reward functions and axioms
│   ├─ ### Reward functions
│   │     MarkovRecursive, ★ <b>RewardFunction</b>
│   └─ ### Axioms for Markov reward
│       ├─ #### Lemma for the γ-indifference axiom
│       │     indiff_mem_Icc
│       └─ #### Dynamic consistency and γ-indifference
│             DynamicConsistency, ▷ <b>γIndifference</b>
│
├─ section DynamicConsistency — ## Dynamic consistency
│   ├─ ### vNM ⇒ (γ-indifference ⇒ dynamic consistency)
│   │     dynamicConsistency_of_γIndifference
│   └─ ### vNM ∧ dynamic consistency ⇒ u(t ⊕ x) = u(t) + F(t, x) u(x) with F(t, x) ≥ 0
│         recursive_of_dynamicConsistency
│
└─ section MarkovReward — ## The Markov reward theorem
      ◆ <b>markov_reward_theorem</b>
</pre>
