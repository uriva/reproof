const tryUploadAttachment = async (
  upload: (x: number) => Promise<number>,
): Promise<number[]> => {
  const uploaded = await upload(1);
  return uploaded >= 0 ? [uploaded] : [];
};

export const sendBrief = async (
  hasImage: boolean,
  upload: (x: number) => Promise<number>,
  send: (attachments: number[]) => Promise<number>,
): Promise<number> => {
  const attachments = hasImage ? await tryUploadAttachment(upload) : [];
  return await send(attachments);
};
