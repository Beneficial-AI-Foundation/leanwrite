# LeanWrite specification 语义审查

日期：2026-12-11。范围：证书 5502 对应的 58 个 PRIMARY specification，以及 13 个 SECONDARY specification、对应证明与所引用的生产实现。

结论：本次没有发现数学上为假的已证明命题，也未发现证书中的逐条描述与 Lean 陈述明显相反。发现的主要问题是**规格覆盖不足**：若干严重错误的替代行为仍满足相关规格。Lean 检查证明的是给定陈述，而不是自动保证陈述足够表达产品功能。

以下“高/中/低”表示加强保证的优先级，不是已确认的生产缺陷严重度。仅以聊天明确提供的要求、证书文字和源码为依据；未读取三个禁止访问的 notes 文件，也没有从旧报告中导入额外产品要求。

## 2026-12-17 分支处理状态

| 发现 | 当前覆盖与待补项 |
| --- | --- |
| R1 保存与重开 | `nativeFile_roundtrip_unstructured` 证明默认元数据下的 native 往返，前提是 RTF 往返成功且 native 文件在大小限制内。回归测试覆盖富文本、页面、批注、命名样式和修订。完整 RTF 编解码和任意有效元数据的往返仍待证明。 |
| R2 格式 | `format_updates_selected_styles` 证明选区应用、选区外保留和输入样式的更新。`copyParagraph_copies_settings` 和 `copyParagraph_preserves_inline` 覆盖段落设置复制。段落规范化的一致性和任意样式补丁的效果仍待证明。 |
| R3 批注 | `moveAnnotations_survivors` 刻画哪些原批注留下及它们的字段和端点。`moveAnnotations_empty_edit` 证明有序范围的批注数组在空编辑时整体不变。 |
| R4 成功条件 | `replaceRich_succeeds` 覆盖范围、字数上限及批注和修订冲突。邮件合并的输出数量、顺序和字面替换已有协议回归测试，通用成功和结果定理仍待补。 |
| R5 协议命令 | `handle_replace_result` 把普通 JSON 替换与结果字符和光标连接起来，前提包含引擎编辑成功及协议的结果校验。列表换行分支、其他命令和 OS 效果仍待验证。 |
| R6 未保存标记 | `markSaved_clears_dirty` 无需额外序列化假设，证明保存基线字段及标记清除。 |

C2 的页面和批注双向校验、C3 的强调字段隔离、C4 的说明修正，以及 C5 的折叠选区输入样式已落实。C1 的覆盖范围见 R5。

## 重新检查与证据

- `make test-proofs` 成功：71 个规格、71 个公开证明，使用固定 Lean 4.35.0-rc3；全新依赖、warnings as errors、公理审计、目录/标记/catalog 一致性以及 28 条依赖边全部通过。另有 4 个图回归测试通过；它们是测试，不是额外证明。
- `bash SRC/TOOLS/lake.sh build LeanWriteProof` 成功。
- 25 个审查用替代规格（19 PRIMARY、6 SECONDARY）以及 3 个具体后果定理通过 Lean kernel 检查。机械比较确认：这些替代命题相对于原文，只替换了被审查的操作，保留了量词、假设和结论结构。它们使用的公理均为标准公理，没有 `sorryAx`。
- 源文件：[specification-review-witnesses.lean.txt](specification-review-witnesses.lean.txt)；原审查的复现命令会输出公理检查结果。已运行的 Lean 文件位于 `tmp/spec-review/WeaknessAudit.lean`。这些定理仅作为审查证据，不加入生产规格计数和依赖图。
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

想象文档里只有一条评论。你执行一次空编辑，既没插入也没删除文字，评论却消失了。现有规格仍然成立：批注数量没增加，留下的批注也都在合法位置、都来自原文档。因为一条都没留下，后两项就没有对象可检查。即使位置计算已经证明正确，也还需要保证该留下的批注确实留下了。

**已核验证据：**`dropAll` 总是返回空数组，仍满足这三条规格。`empty_edit_loses_comment` 具体展示了空编辑后丢掉唯一评论的情形。

建议补上三项保证：

- 该保留的批注逐条保留，并明确编辑后各自的位置。
- 只有符合删除规则的批注才会消失，符合规则的也确实会被删除。
- 空编辑保留整个批注数组。对普通编辑，要明确表格等特殊批注的字段和位置如何更新。

### R4 中：替换和邮件合并缺少对成功及结果的保证

位置：`Stability/Editing.lean:28,36`、`Correctness/Editing.lean:48,59`、`Correctness/Validation.lean:21`、`Stability/Validation.lean:29`。

比如，把“你好”换成“您好”。现有规格规定了某些输入该报什么错，也规定了成功时文字应该怎样变，却没有保证符合所有条件的替换会成功。邮件合并也类似。现有规格涉及修订跟踪和批量记录数，但没有保证模板里的姓名会换成每条记录的姓名，也没有保证两条合格记录会生成两份文档。

**已核验证据：**替代的替换函数遇到无效范围就报范围错误，其他情况一律报超限，仍满足四条规格。`valid_empty_replacement_is_rejected` 展示了合法空替换也会被这个替代函数拒绝。两个替代的合并函数即使始终报错，也满足对应的两条规格。

建议明确哪些输入必须成功，以及成功后应得到什么。替换的条件要包括修订跟踪、批注或修订重叠等限制。命令入口 `handle` 还会检查结果的大小和结构，也要计入。邮件合并应说明每条记录如何替换字段、生成几份文档、按什么顺序输出、哪些样式和元数据要保留。如果记录值本身长得像占位符，也应按原文插入。

### R5 中：协议规格保证转交结果，命令本身仍需验证

位置：`Correctness/Protocol.lean:24,44,54`。

以“替换文字”为例。现有规格说明命令处理完后，该把哪个回复和编辑器状态交给下一轮。它们没有检查替换本身是否算出了正确结果。`main_uses_dispatch` 把这套派发流程和实际入口连起来，因而能说明程序入口采用了这套流程。读写文件、剪贴板和打印等系统操作仍在现有规格范围之外。

**证据：**这条结论来自对源码和命题依赖的检查。证书里这三条规格的表述也限于派发流程。

建议为每条命令写清楚：给定输入和当前状态，应该返回什么，以及哪些状态条件必须始终成立。如果要保证文件确实写入、剪贴板内容正确或其他系统效果，还需要分别描述并验证这些操作。

### R6 低：清除“未保存”标记的证明还有一个前提

位置：`Correctness/History.lean:98`。

`dirty` 表示文档有未保存的修改。现有定理 `markSaved_clean` 证明，执行 `markSaved` 后这个标记会清除，前提是附加信息序列化后得到的字符串不为空，也就是 `(snapshotExtras e.now).isEmpty = false`。

审查没发现实际代码会生成空串。当前公开规格还缺一条证明：对所有要覆盖的编辑器状态，这个字符串都非空。证书已明确列出这个前提。

建议先证明非空，再推出无需额外前提的结论。也可以补一条规格，明确 `markSaved` 会把什么值存进 `saved` 和 `savedExtras`。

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
