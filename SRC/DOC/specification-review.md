# LeanWrite specification 语义审查

日期：2026-12-11。范围：证书 5502 对应的 58 个 PRIMARY specification，以及 13 个 SECONDARY specification、对应证明与所引用的生产实现。

结论：本次没有发现数学上为假的已证明命题，也未发现证书中的逐条描述与 Lean 陈述明显相反。发现的主要问题是**规格覆盖不足**：若干严重错误的替代行为仍满足相关规格。Lean 检查证明的是给定陈述，而不是自动保证陈述足够表达产品功能。

以下“高/中/低”表示加强保证的优先级，不是已确认的生产缺陷严重度。仅以聊天明确提供的要求、证书文字和源码为依据；未读取三个禁止访问的 notes 文件，也没有从旧报告中导入额外产品要求。

## 重新检查与证据

- `make test-proofs` 成功：71 个规格、71 个公开证明，使用固定 Lean 4.35.0-rc3；全新依赖、warnings as errors、公理审计、目录/标记/catalog 一致性以及 28 条依赖边全部通过。另有 4 个图回归测试通过；它们是测试，不是额外证明。
- `bash SRC/TOOLS/lake.sh build LeanWriteProof` 成功。
- 25 个审查用替代规格（19 PRIMARY、6 SECONDARY）以及 3 个具体后果定理通过 Lean kernel 检查。机械比较确认：这些替代命题相对于原文，只替换了被审查的操作，保留了量词、假设和结论结构。它们使用的公理均为标准公理，没有 `sorryAx`。
- 源文件：[specification-review-witnesses.lean.txt](specification-review-witnesses.lean.txt)；公理输出：[specification-review-witnesses.log](specification-review-witnesses.log)。已运行的 Lean 文件位于 `tmp/spec-review/WeaknessAudit.lean`。这些定理仅作为审查证据，不加入生产规格计数和依赖图。
- 复现：把上述 `.lean.txt` 文件复制到 `tmp/spec-review/WeaknessAudit.lean`，执行 `bash SRC/TOOLS/lake.sh env lean -DwarningAsError=true tmp/spec-review/WeaknessAudit.lean`。
- 未修改生产 CODE/SPEC/PROOF、catalog 或图。未运行完整应用测试或 GUI 测试。未比较本地源码与证书提交快照的逐字节一致性。

## 具体发现

### R1 高：缺少保存后重开的正向内容保持规格

位置：`SPECS_FOR_HUMAN/Privacy/Serialization.lean:13,20` 和 `SPECS_FOR_HUMAN/Correctness/Serialization.lean:13,23,31`（均相对 `SRC/LEAN/SPEC/LeanWriteSpec/`）。

两条 Privacy 规格只证明选择位置及未来输入样式不影响 `nativeFile`；`no_full_snapshot_decoder` 证明完整瞬时状态无法总被恢复；两条 Unicode PRIMARY 规格只覆盖补充字符的编码公式和默认解码器上的单字符代理对恢复。它们均未陈述 `readNative (nativeFile s)` 保持持久化内容。

**已核验证据：**将 `nativeFile` 替换成恒返回 JSON `null` 的函数后，两条 Privacy 规格和“不存在完整 snapshot 解码器”规格仍同时成立。这个保存器会丢掉所有内容；见 `witness_nativeFile_omits_selection`、`witness_nativeFile_omits_typing`、`witness_no_full_snapshot_decoder`。这是保证缺口，不是对实际保存器行为的指控。

建议：定义持久化投影（文字、应保留的样式、页面、批注、命名样式、修订等）与明确的可往返输入域，证明解码成功且投影相等。排除故意不保存的选择/typing/history；保留 RTF 2 MB、native 10 MB、格式有效性等真实限制，不能直接把所有 `Snapshot` 都当成可保存域。可先证明较窄的文字保持，再扩展到受支持样式与元数据。

### R2 高：现有规格允许改格式时什么都不做

位置：`Correctness/Formatting.lean:13,21,29,37,45,60,71` 及 `SECONDARY_SPECS/Formatting.lean`。

选中“你好”并点击加粗，现有规格保证操作成功后仍是“你好”，字数也没变。还缺一条保证：选中的字确实变粗了。类似地，段落规范化保留了文字，却没有保证同一段的段落设置变得一致。

**已核验证据：**让格式命令报告成功并返回原来的编辑器，让段落规范化和复制段落设置也原样返回，仍能满足相关 13 条 PRIMARY/SECONDARY 规格。`copy_does_not_copy_alignment` 给了一个具体例子：把居中段落的设置复制到未居中的目标，替代实现返回的目标仍未居中。这说明规格允许这种结果。另有一条规格 `setStyle_value` 已经保证能读回请求设置的值，但还没有完整保证其他字段保持原样。

建议保留“不改字、不改字数”的保证，并补上格式应该怎样变化：

- 选中文字时，请求的格式作用于应修改的范围。范围之外的格式和未指定的字段保持原样。
- 只有光标、没有选中文字时，更新接下来输入的文字所用的样式。
- 规范化后，同一段内的段落设置一致。复制段落设置后，目标采用来源的段落设置，同时保留目标的字体、字号等内联样式。

### R3 高：批注规格允许把所有批注都删掉

位置：`Stability/Anchors.lean:20,27`、`Correctness/Anchors.lean:41`。

数量不增加、所有幸存项范围合法、所有幸存项身份来自原集合，这三条都是单向条件，没有要求任何应保留的批注必须存在。

**已核验证据：**`dropAll` 恒返回空数组，三条命题全部成立。`empty_edit_loses_comment` 展示连“不插入也不删除”的空编辑都可以丢掉唯一评论，仍不违反这三条规格。边界位置函数的四条精确位置规格不能补上批注集合的存在性缺口。

建议：证明每个未被删除规则覆盖的原批注都有对应输出，并精确描述其新位置；证明删除条件的双向刻画；特别加入空编辑保持整个批注数组。实际实现有 table 等特殊处理，不能不加区分地要求所有批注字段/位置都原样不动。

### R4 中：替换和邮件合并缺少成功性／主要功能规格

位置：`Stability/Editing.lean:28,36`、`Correctness/Editing.lean:48,59`、`Correctness/Validation.lean:21`、`Stability/Validation.lean:29`。

替换有两条错误拒绝规格和两条“如果成功则……”规格；邮件合并只证明成功时 tracking 已解决，以及批量记录数在 1–1000 内，没有证明字段替换结果或输出文件数与记录对应。

**已核验证据：**替换函数在范围无效时返回指定范围错误，在其他所有情况下都返回指定超限错误，仍满足现有四条替换规格；两个邮件合并函数始终报错，也满足对应的两个规格。`valid_empty_replacement_is_rejected` 给出合法空替换仍被拒绝的实例。这不是说生产函数一直报错。

建议：在完整允许条件下证明成功并描述结果。替换域必须考虑 tracking、批注/修订重叠等实际拒绝条件；应用 `handle` 还另有大小和结构后检查，不能把 helper 成功等同协议成功。合并需约束字段替换、顺序、字面值不递归展开、输出数及样式/元数据保持。

### R5 中：协议规格约束派发，不约束命令处理正确性及系统效果

位置：`Correctness/Protocol.lean:24,44,54`。

`main_uses_dispatch` 将生产入口与派发循环连接起来，避免模型完全脱离运行入口，这是有用的。但 `handle` 在该命题中作为调用保留，接受/拒绝结果规格只规定把哪个 reply/editor 传给 continuation；没有说明命令应该计算什么结果。文件、剪贴板、打印和 OS 效果也未被建模。

证据类型：源码/命题依赖审查，没有为此构造整套替代运行时，也没有宣称验证了 OS 行为。

建议：按已有命令增加输入/结果关系和允许状态不变量；若要进一步声称系统效果保证，需要单独建模对应边界。不能从三条派发规格推导“所有命令正确”“不会崩溃”或“数据不会外传”。证书目前的逐条表述较窄，本次没有判定它们虚假。

### R6 低：清除 dirty 的保证仍依赖未消除的序列化假设

位置：`Correctness/History.lean:98`。

`markSaved_clean` 明确要求 `(snapshotExtras e.now).isEmpty = false`。没有发现该假设矛盾，也没有发现实际 serializer 输出空串；但当前公开规格没有证明它对所有目标 editor 都成立，因此不能直接引用为无条件保证。证书文字保留了条件，本条没有文字误导问题。

建议：证明 serializer 的非空性质并给出无条件推论，或额外陈述 saved/savedExtras 的精确赋值关系。不能未经证明直接删掉假设。

## 没有判为错误的内容

`select_succeeds_iff` 和支持规格 `checkRange_iff` 给出真正的双向可接受条件；`textDocument_plainText` 是正向完整文字往返；`replaceRich_characters` 精确约束成功替换的文字顺序；历史的 changed-commit/undo 结果不是仅靠 undo/redo 都不做事就能全部满足。边界 before/inside/after 的公式也有实质内容。

页面规格只声称尺寸和可用区域。它与当前证书描述相符；虽然实现还有 header/footer/number 等校验，本次没有把“未覆盖所有实现检查”自动判作规格写错。类似地，Privacy 的两条局部非干扰性质是真命题，但它们不等于整个应用的隐私保证。

没有找到显式 `False` 假设或明显不可能满足的前提来使整套陈述空洞；“可由某个退化替代实现满足”与“当前实现上的前提永不满足”是两回事。

## 逐项审查索引

“范围清楚”仅表示本次未发现该局部陈述有错，并不保证功能集合已经完整。R1–R6 对应上面的覆盖缺口；SECONDARY 不重复计入证书的 58 项。

| 类型 | 分类/组 | 规格 | 结果 | 源码 |
|---|---|---|---|---|
| SECONDARY | Editing | `checkRange_iff` | 范围清楚；未发现局部陈述错误 | [Editing.lean:13](../LEAN/SPEC/LeanWriteSpec/SECONDARY_SPECS/Editing.lean#L13) |
| SECONDARY | Editing | `checkRange_rejects` | 范围清楚；未发现局部陈述错误 | [Editing.lean:20](../LEAN/SPEC/LeanWriteSpec/SECONDARY_SPECS/Editing.lean#L20) |
| PRIMARY | Correctness | `select_spec` | 范围清楚；未精确规定 typing 的取值 | [Editing.lean:13](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Editing.lean#L13) |
| PRIMARY | Stability | `select_indices_safe` | 范围清楚；未发现局部陈述错误 | [Editing.lean:13](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Stability/Editing.lean#L13) |
| PRIMARY | Stability | `select_succeeds_iff` | 范围清楚；未发现局部陈述错误 | [Editing.lean:21](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Stability/Editing.lean#L21) |
| PRIMARY | Correctness | `textDocument_size` | 范围清楚；未发现局部陈述错误 | [Editing.lean:27](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Editing.lean#L27) |
| PRIMARY | Correctness | `textDocument_plainText` | 范围清楚；未发现局部陈述错误 | [Editing.lean:34](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Editing.lean#L34) |
| PRIMARY | Correctness | `plainText_length` | 范围清楚；未发现局部陈述错误 | [Editing.lean:41](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Editing.lean#L41) |
| PRIMARY | Stability | `replaceRich_rejects_range` | R4：缺少允许域上的成功/完整效果 | [Editing.lean:28](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Stability/Editing.lean#L28) |
| PRIMARY | Stability | `replaceRich_rejects_size` | R4：缺少允许域上的成功/完整效果 | [Editing.lean:36](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Stability/Editing.lean#L36) |
| PRIMARY | Correctness | `replaceRich_size_and_caret` | R4：缺少允许域上的成功/完整效果 | [Editing.lean:48](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Editing.lean#L48) |
| PRIMARY | Correctness | `replaceRich_characters` | R4：缺少允许域上的成功/完整效果 | [Editing.lean:59](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Editing.lean#L59) |
| PRIMARY | Correctness | `undo_redo` | 范围清楚；未发现局部陈述错误 | [History.lean:13](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/History.lean#L13) |
| PRIMARY | Correctness | `redo_undo` | 范围清楚；未发现局部陈述错误 | [History.lean:21](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/History.lean#L21) |
| PRIMARY | Correctness | `undo_empty` | 范围清楚；未发现局部陈述错误 | [History.lean:29](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/History.lean#L29) |
| PRIMARY | Correctness | `redo_empty` | 范围清楚；未发现局部陈述错误 | [History.lean:36](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/History.lean#L36) |
| SECONDARY | History | `commit_snapshot` | 范围清楚；未发现局部陈述错误 | [History.lean:13](../LEAN/SPEC/LeanWriteSpec/SECONDARY_SPECS/History.lean#L13) |
| PRIMARY | Correctness | `commit_preserves_saved` | 范围清楚；未发现局部陈述错误 | [History.lean:43](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/History.lean#L43) |
| PRIMARY | Stability | `changed_commit_history` | 范围清楚；未发现局部陈述错误 | [History.lean:13](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Stability/History.lean#L13) |
| PRIMARY | Correctness | `unchanged_commit_history` | 范围清楚；未发现局部陈述错误 | [History.lean:51](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/History.lean#L51) |
| PRIMARY | Stability | `commit_history_bound` | 范围清楚；未发现局部陈述错误 | [History.lean:22](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Stability/History.lean#L22) |
| PRIMARY | Correctness | `changed_commit_undo` | 范围清楚；未发现局部陈述错误 | [History.lean:59](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/History.lean#L59) |
| PRIMARY | Correctness | `undo_preserves_saved` | 范围清楚；未发现局部陈述错误 | [History.lean:67](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/History.lean#L67) |
| PRIMARY | Correctness | `redo_preserves_saved` | 范围清楚；未发现局部陈述错误 | [History.lean:75](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/History.lean#L75) |
| PRIMARY | Stability | `undo_history_total` | 范围清楚；未发现局部陈述错误 | [History.lean:29](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Stability/History.lean#L29) |
| PRIMARY | Stability | `redo_history_total` | 范围清楚；未发现局部陈述错误 | [History.lean:36](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Stability/History.lean#L36) |
| PRIMARY | Stability | `commit_total_history_bound` | 范围清楚；未发现局部陈述错误 | [History.lean:43](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Stability/History.lean#L43) |
| PRIMARY | Correctness | `markSaved_preserves_state` | 范围清楚；未发现局部陈述错误 | [History.lean:83](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/History.lean#L83) |
| PRIMARY | Correctness | `markSaved_idempotent` | 范围清楚；未发现局部陈述错误 | [History.lean:91](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/History.lean#L91) |
| PRIMARY | Correctness | `markSaved_clean` | R6：显式条件尚未消除 | [History.lean:98](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/History.lean#L98) |
| SECONDARY | Formatting | `format_characters` | R2：允许无效果实现 | [Formatting.lean:13](../LEAN/SPEC/LeanWriteSpec/SECONDARY_SPECS/Formatting.lean#L13) |
| PRIMARY | Correctness | `format_plainText_and_size` | R2：允许无效果实现 | [Formatting.lean:13](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Formatting.lean#L13) |
| SECONDARY | Formatting | `setInline_characters` | R2：允许无效果实现 | [Formatting.lean:21](../LEAN/SPEC/LeanWriteSpec/SECONDARY_SPECS/Formatting.lean#L21) |
| PRIMARY | Correctness | `setInline_plainText_and_size` | R2：允许无效果实现 | [Formatting.lean:21](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Formatting.lean#L21) |
| SECONDARY | Formatting | `setParagraph_characters` | R2：允许无效果实现 | [Formatting.lean:29](../LEAN/SPEC/LeanWriteSpec/SECONDARY_SPECS/Formatting.lean#L29) |
| PRIMARY | Correctness | `setParagraph_plainText_and_size` | R2：允许无效果实现 | [Formatting.lean:29](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Formatting.lean#L29) |
| SECONDARY | Formatting | `applyNamedStyle_characters` | R2：允许无效果实现 | [Formatting.lean:37](../LEAN/SPEC/LeanWriteSpec/SECONDARY_SPECS/Formatting.lean#L37) |
| PRIMARY | Correctness | `applyNamedStyle_plainText_and_size` | R2：允许无效果实现 | [Formatting.lean:37](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Formatting.lean#L37) |
| SECONDARY | Formatting | `normalizeParagraphs_characters` | R2：允许无效果实现 | [Formatting.lean:45](../LEAN/SPEC/LeanWriteSpec/SECONDARY_SPECS/Formatting.lean#L45) |
| PRIMARY | Correctness | `normalizeParagraphs_plainText` | R2：允许无效果实现 | [Formatting.lean:45](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Formatting.lean#L45) |
| SECONDARY | Formatting | `normalizeParagraphs_size` | R2：允许无效果实现 | [Formatting.lean:52](../LEAN/SPEC/LeanWriteSpec/SECONDARY_SPECS/Formatting.lean#L52) |
| PRIMARY | Correctness | `restyle_characters` | 范围清楚；未发现局部陈述错误 | [Formatting.lean:52](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Formatting.lean#L52) |
| PRIMARY | Correctness | `copyParagraph_preserves_inline` | R2：允许无效果实现 | [Formatting.lean:60](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Formatting.lean#L60) |
| PRIMARY | Correctness | `copyParagraph_idempotent` | R2：允许无效果实现 | [Formatting.lean:71](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Formatting.lean#L71) |
| PRIMARY | Correctness | `setStyle_value` | 范围清楚；getter/setter 联动不涵盖所有字段保持 | [Formatting.lean:78](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Formatting.lean#L78) |
| PRIMARY | Correctness | `setStyle_idempotent` | 范围清楚；未发现局部陈述错误 | [Formatting.lean:85](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Formatting.lean#L85) |
| PRIMARY | Correctness | `moveBoundary_before` | 范围清楚；未发现局部陈述错误 | [Anchors.lean:13](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Anchors.lean#L13) |
| PRIMARY | Correctness | `moveBoundary_after` | 范围清楚；未发现局部陈述错误 | [Anchors.lean:20](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Anchors.lean#L20) |
| PRIMARY | Correctness | `moveBoundary_inside` | 范围清楚；未发现局部陈述错误 | [Anchors.lean:27](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Anchors.lean#L27) |
| SECONDARY | Anchors | `moveBoundary_bounded` | 范围清楚；未发现局部陈述错误 | [Anchors.lean:13](../LEAN/SPEC/LeanWriteSpec/SECONDARY_SPECS/Anchors.lean#L13) |
| PRIMARY | Stability | `moveBoundary_monotone` | 范围清楚；未发现局部陈述错误 | [Anchors.lean:13](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Stability/Anchors.lean#L13) |
| PRIMARY | Correctness | `moveBoundary_empty_edit` | 范围清楚；未发现局部陈述错误 | [Anchors.lean:34](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Anchors.lean#L34) |
| PRIMARY | Stability | `moveAnnotations_count` | R3：允许输出空批注集合 | [Anchors.lean:20](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Stability/Anchors.lean#L20) |
| PRIMARY | Correctness | `moveAnnotations_preserves_identity` | R3：允许输出空批注集合 | [Anchors.lean:41](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Anchors.lean#L41) |
| PRIMARY | Stability | `moveAnnotations_bounds` | R3：允许输出空批注集合 | [Anchors.lean:27](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Stability/Anchors.lean#L27) |
| PRIMARY | Correctness | `checkText_iff` | 范围清楚；未发现局部陈述错误 | [Validation.lean:13](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Validation.lean#L13) |
| PRIMARY | Stability | `validatePage_dimensions` | 范围清楚：尺寸/可用区域，非完整验证器规格 | [Validation.lean:13](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Stability/Validation.lean#L13) |
| PRIMARY | Stability | `validateAnnotation_range` | 范围清楚：端点约束，非完整注释验证器规格 | [Validation.lean:21](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Stability/Validation.lean#L21) |
| PRIMARY | Stability | `mergeFiles_record_limit` | R4：缺少允许域上的成功/完整效果 | [Validation.lean:29](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Stability/Validation.lean#L29) |
| PRIMARY | Correctness | `mergeRecord_requires_resolved_tracking` | R4：缺少允许域上的成功/完整效果 | [Validation.lean:21](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Validation.lean#L21) |
| PRIMARY | Correctness | `supplementary_unicode_roundtrip` | R1：局部结果正确；不保证文件内容往返 | [Serialization.lean:13](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Serialization.lean#L13) |
| PRIMARY | Correctness | `escape_supplementary` | R1：局部结果正确；不保证文件内容往返 | [Serialization.lean:23](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Serialization.lean#L23) |
| SECONDARY | Serialization | `utf16_high_unit` | R1：局部结果正确；不保证文件内容往返 | [Serialization.lean:13](../LEAN/SPEC/LeanWriteSpec/SECONDARY_SPECS/Serialization.lean#L13) |
| SECONDARY | Serialization | `utf16_signed_unit` | R1：局部结果正确；不保证文件内容往返 | [Serialization.lean:20](../LEAN/SPEC/LeanWriteSpec/SECONDARY_SPECS/Serialization.lean#L20) |
| SECONDARY | Serialization | `utf16_pair_decodes` | R1：局部结果正确；不保证文件内容往返 | [Serialization.lean:27](../LEAN/SPEC/LeanWriteSpec/SECONDARY_SPECS/Serialization.lean#L27) |
| PRIMARY | Privacy | `nativeFile_omits_selection` | R1：局部结果正确；不保证文件内容往返 | [Serialization.lean:13](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Privacy/Serialization.lean#L13) |
| PRIMARY | Privacy | `nativeFile_omits_typing` | R1：局部结果正确；不保证文件内容往返 | [Serialization.lean:20](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Privacy/Serialization.lean#L20) |
| PRIMARY | Correctness | `no_full_snapshot_decoder` | R1：局部结果正确；不保证文件内容往返 | [Serialization.lean:31](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Serialization.lean#L31) |
| PRIMARY | Correctness | `main_uses_dispatch` | R5：派发关系正确；没有命令效果保证 | [Protocol.lean:24](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Protocol.lean#L24) |
| PRIMARY | Correctness | `rejected_command_preserves_state` | R5：派发关系正确；没有命令效果保证 | [Protocol.lean:44](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Protocol.lean#L44) |
| PRIMARY | Correctness | `accepted_command_uses_next` | R5：派发关系正确；没有命令效果保证 | [Protocol.lean:54](../LEAN/SPEC/LeanWriteSpec/SPECS_FOR_HUMAN/Correctness/Protocol.lean#L54) |
