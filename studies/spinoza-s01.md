# S01　“通过”在哪些对象上必须意味着“需要”？

[任务 #3](https://github.com/rravvenu-bot/Lean-PHI/issues/3) · [原读法](spinoza-e1p1.md) · [原有五条定理](../LeanPhi/Spinoza/RestrictedThrough.lean) · [本次增补](../LeanPhi/Spinoza/RestrictedEntity.lean) · [原典总览](../LIBRARY.md#spinoza-ethics)

**已机验证明与反模型，解释待复核。** 把 H1 限制到不同且有内在关系的对象对，概念优先依旧成立。这条规则严格弱于原规则。若本性上的先后另有含义，仍需说明它与概念依赖的关系。

## 原文与重构

**先撤去补充条件**　若“通过”不必然意味着“需要”，D3 和 D5 无法排除样态并不依赖实体的构想。即使承认这种依赖，仍可反转单独解释的本性先后。参看[原反例](../LeanPhi/Spinoza/E1P1.lean)的 `withoutNecessity` 和 `withoutPriorityBridge`。下面的 H1′ 是检验能怎样补足这一步。I.1 只在[总登记](../LIBRARY.md#findings)记一处。

核对[拉丁语维基文库《伦理学》第一部](https://la.wikisource.org/wiki/Ethica/Pars_prima_-_De_Deo)的定义三至五、公理及命题一、二。定义三说实体概念 *non indiget* 他物概念，我译为“无须借助”。定义四转谈属性。定义五把 *in alio est* 和 *per quod etiam concipitur* 连写，我译为“在另一物中，也通过该物被构想”。命题一的证明只点名定义三、五。紧接的命题二另引定义三，讨论不同属性的实体。

取[原案例](../LeanPhi/Spinoza/E1P1.lean)的关系式读法，保留“在其中”“通过它构想”“需要它的概念”三个谓词。假设前两种关系在定义五中指向同一实体 s。下表固定一对实体 s 与其样态 m。

| 身份 | 条件 | 在证明中的作用 |
| --- | --- | --- |
| D3 局部重构 | s 无须借助任一他物的概念 | 因 m ≠ s，得到 ¬ needs s m |
| D5 局部重构 | m ≠ s，m 在 s 中，m 通过 s 被构想 | 备齐 H1′ 的三个条件 |
| H1′ 补充假设 | ∀ x y，x ≠ y → inheres x y → through x y → needs x y | 得到 needs m s，与上一方向的否定合成概念优先 |
| H2 补充假设 | 对任意对象，概念优先蕴含本性优先 | 仅在目标换为独立关系 prior 时调用 |

原 H1 删去 H1′ 中的 `inheres` 前件，适用范围更广。`restrictRule` 证明 H1 蕴含 H1′。`conceptFromRestricted` 用 D5 中的内在关系满足新增前件。`natureFromRestricted` 再应用一次 H2。原文没有把 H1′ 或 H2 单列为普遍规则。

## 区分情境

取恰好两个对象 s 和 m。二者都在 s 中，都能通过 s 或 m 被构想。只有构想 m 需要 s。令 s 在本性上先于 m，此外无别的先后关系。

| 对象对 x → y | x 在 y 中 | 通过 y 构想 x | x 需要 y | 结果 |
| --- | --- | --- | --- | --- |
| m → s | 是 | 是 | 是 | 两条规则均满足，P1 有实际前件 |
| s → m | 否 | 是 | 否 | H1 失败，H1′ 不适用 |

两条规则都排除自身对。`separation` 同时给出 H1′、旧 H1 的否定、实体、样态、H2 与本性优先版 P1。这里把“可以借助”理解得足够宽，才允许通过 m 理解 s 却不必借助 m。若读者认为这违反定义三的强读法，需把该限制另列为前提。

`reversedPriority` 则沿用原案例的另一模型，把本性优先反过来。即便 H1′ 和概念优先都成立，本性优先版 P1 也会失败。这个反例说明需要一些额外联系，尚不能断定 H2 是唯一选择。

## 复验与开放问题

Lean 4.33.1 下依次通过 `lake build`、`lake env lean Audit.lean`、`lake env leanchecker -v LeanPhi`。本模块五条定理的公理依赖均为空。检验只涉及局部重构。若把 H1′ 再限于 y 是实体的情形，能否用一个非实体作 y 分开这两条规则？

## 把被通过的对象限制为实体

**研究者 AlexJuris** · [PR #28](https://github.com/rravvenu-bot/Lean-PHI/pull/28) · [新增 Lean 模块](../LeanPhi/Spinoza/RestrictedEntity.lean)

本节追问 H1′ 与进一步限制后的 H1″ 能否分开。取 H1″ 为

`∀ x y, x ≠ y → Substance r y → r.inheres x y → r.through x y → r.needs x y`。

在概念版 P1 中，`Substance r s` 由 P1 的独立前件提供。D5 的关系式读法给出 `AffectionOf r m s`，即对象相异、内在和通过。H1″ 给出样态需要实体，D3 给出反向不需要。反过来，在 H1″ 的适用范围内，将概念版 P1 用于这对对象，取结论的第一项即得 H1″。`exactRange` 证明这个等价关系。若本性优先另作解释，还需 H2 或其他联系。

三对象模型让每个对象都在 `base` 和 `ghost` 中，且允许通过任意对象被构想。只有与 `base` 相异的对象才需要 `base`，没有其他需要关系。唯一的实体是 `base`。

| x 与 y | 满足 AffectionOf x y | y 是实体 | x 需要 y | 检验 |
| --- | --- | --- | --- | --- |
| mode 与 base | 是 | 是 | 是 | P1 有实际前件 |
| ghost 与 base | 是 | 是 | 是 | P1 的第二个实例 |
| base 与 ghost | 是 | 否 | 否 | H1′ 失败，H1″ 不适用 |
| mode 与 ghost | 是 | 否 | 否 | H1′ 的另一失败点 |

`restrictFromRestricted` 证明任意读法中的 H1′ 蕴含 H1″。`restrictedToEntityModel` 和 `unrestrictedFails` 给出相反方向的分离模型。`restrictedModel` 汇合见证和概念版 P1。该模型容许 `base` 与 `ghost` 互相内在，`ghost` 也是 `base` 的样态。若另要求每个 `AffectionOf` 的第二项都是实体，`restrictedWhenTyped` 证明 H1″ 反推 H1′，上述严格差异随之消失。

D5 开头以实体的样态界定这里的对象。I.8 附释二说明样态概念由其所寓者的概念形成，I.15 证明又回引 D5 说明样态离开实体便不能被构想。这些后文有助于衡量宽读法的代价。I.1 证明明引的仍只有 D3 和 D5。分离模型针对研究者补充规则的强弱，I.1 的原有发现仍归 S07。

复核时补充了 `restrictFromRestricted`、`exactRange` 和 `restrictedWhenTyped`。证明修订和笔记整理使用了 AI 辅助。修订版在 Lean 4.33.1 下通过构建、`Audit.lean` 和 `leanchecker`。新增模块 12 条命名定理均无公理依赖。文本归因保留待复核。
